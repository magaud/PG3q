Require Import PG32.pg32_inductive PG32.pg32_inj_surj_bij.
From Stdlib Require Import Arith.PeanoNat Bool.Bool List.
Import ListNotations.

Check Point.
Check Line.

Check [[P0;P1;P4;P7]; [P0;P4;P8;P12]].

Check l_from_points.
Check points_from_line.

Definition not_in {A : Type} (eq : A -> A -> bool) (x y : A) '((t1, t2, t3) : A * A * A) : A :=
  if negb (eq t1 x) && negb (eq t1 y) then t1
  else if negb (eq t2 x) && negb (eq t2 y) then t2
  else t3.

Eval compute in not_in eqP P2 P0 (points_from_line (l_from_points P1 P2)).

Definition third_point x y :=
  not_in eqP x y (points_from_line (l_from_points x y)).

Eval compute in third_point P0 P2.

Definition full_col '((p,q,r,s) : Point*Point*Point*Point) (x:Point) : Point :=
  let p0 := p in
  let p1 := q in
  let p2 := third_point p0 p1 in
  let p3 := r in
  let p4 := third_point p0 p3 in
  let p5 := third_point p1 p3 in
  let p6 := third_point p2 p3 in
  let p7 := s in
  let p8 := third_point p0 p7 in
  let p9 := third_point p1 p7 in
  let p10 := third_point p2 p7 in
  let p11 := third_point p3 p7 in
  let p12 := third_point p4 p7 in
  let p13 := third_point p5 p7 in
  let p14 := third_point p6 p7 in
  match x with
  | P0 => p0
  | P1 => p1
  | P2 => p2 (*third_point p q*)
  | P3 => p3
  | P4 => p4
  | P5 => p5
  | P6 => p6
  | P7 => p7
  | P8 => p8
  | P9 => p9
  | P10 => p10
  | P11 => p11
  | P12 => p12
  | P13 => p13
  | P14 => p14
  end.

Lemma full_col_bij : bij (full_col (P0,P1,P4,P11)).
Proof.
  apply surj_bij_point.
  unfold surj.
  intros.
destruct y; simpl.
par: solve  [ exists P0; reflexivity
             | exists P1; reflexivity
             | exists P2; reflexivity
             | exists P3; reflexivity
             | exists P4; reflexivity
             | exists P5; reflexivity
             | exists P6; reflexivity
             | exists P7; reflexivity
             | exists P8; reflexivity
             | exists P9; reflexivity
             | exists P10; reflexivity
             | exists P11; reflexivity
             | exists P12; reflexivity
             | exists P13; reflexivity
             | exists P14; reflexivity].
Qed.

(*Definition np := [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14].*)
Definition lp := [P0; P1; P2; P3; P4; P5; P6; P7; P8; P9; P10; P11; P12; P13; P14].
Check eqP.

Fixpoint remove_first {A : Type} (eqb : A -> A -> bool) (x : A) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: tl => if eqb x y then tl else y :: remove_first eqb x tl
  end.

(*
Fixpoint remove_smaller {A : Type} (leb : A -> A -> bool) (x : A) (l : list A) : list A :=
  match l with
  | [] => []
  | y :: tl => if leb y x then remove_smaller leb x tl else y :: remove_smaller leb x tl
  end.

Definition ltP x y := leP x y && negb (eqP x y).
Eval compute in ltP P0 P1.
*)

Definition rm p l := remove_first eqP p l.

Definition outside_line x y l := rm x (rm y (rm (third_point x y) l)).

Definition outside_plane x y z l :=
  rm x (rm y (rm z (rm (third_point x y) (rm (third_point x z) (rm (third_point y z) (rm (third_point z (third_point x y)) l)))))).

Eval compute in rm P3 lp.
Eval compute in outside_line P4 P5 lp .
Eval compute in outside_plane P4 P5 P12 lp.

(*
Definition rms p l := remove_smaller leP p l.
Definition outsides_line x y l := rms x (rms y (rms (third_point x y) l)).
Definition outsides_plane x y z l :=
  rms x (rms y (rms z (rms (third_point x y) (rms (third_point x z) (rms (third_point y z) (rms (third_point z (third_point x y)) l)))))).
 *)

Definition level1 t := map (fun x => (t,x)) (rm t lp).
Eval compute in level1 P3.

Definition level2 '(x,y) := map (fun t => (x,y,t)) (outside_line x y lp).

Definition level3 '(x,y,z) := map (fun t => (x,y,z,t)) (outside_plane x y z lp).

Definition all_collineations := flat_map level3 (flat_map level2 (flat_map level1 lp)).

Eval compute in all_collineations.
Eval compute in length all_collineations.
