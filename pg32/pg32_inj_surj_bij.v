From HB Require Import structures.
From mathcomp Require Import all_ssreflect perm fingroup.
From PG32 Require Import pg32_inductive.

(** Operations *)

Definition inj {A:Set} {B:Set} (f : A -> B) :=
  forall x y, f x = f y -> x = y.

Definition surj {A:Set} {B:Set} (f : A -> B) :=
  forall y, exists x, f x = y.

Definition bij {A:Set} {B:Set} (f:A->B) : Prop  := (inj f) /\ (surj f).

(** Point can be view as a finite type *)

Definition p2o (p : Point) : 'I_15 :=
  match p with
  | P0  => inord 0
  | P1  => inord 1
  | P2  => inord 2
  | P3  => inord 3
  | P4  => inord 4
  | P5  => inord 5
  | P6  => inord 6
  | P7  => inord 7
  | P8  => inord 8
  | P9  => inord 9
  | P10 => inord 10
  | P11 => inord 11
  | P12 => inord 12
  | P13 => inord 13
  | P14 => inord 14
  end.

Definition o2p (i : 'I_15) : Point :=
  match val i with
  | 0 => P0
  | 1 => P1
  | 2 => P2
  | 3 => P3
  | 4 => P4
  | 5 => P5
  | 6 => P6
  | 7 => P7
  | 8 => P8
  | 9 => P9
  | 10 => P10
  | 11 => P11
  | 12 => P12
  | 13 => P13
  | 14 => P14
  | _ => P0 end.


Lemma point_ordK : cancel p2o o2p (*  forall p : Point, o2p (p2o p) = p.*).
Proof.
by case; rewrite /o2p /= inordK.
Qed.

Lemma ord_pointK : forall i : 'I_15, p2o (o2p i) = i.
Proof.
move=> x; apply: val_inj; case: x.
by do 15! [ case=> [?|//]; first by rewrite /= inordK ].
Qed.

HB.instance Definition _ := Finite.copy Point (can_type point_ordK). 

Lemma inj_surj_point :
  forall f : Point -> Point,
    inj f -> surj f.
Proof.
move=> f Hinj y.
by exists (invF Hinj y); rewrite f_invF.
Qed.

Lemma surj_inj_point : 
  forall f : Point -> Point,
    surj f -> inj f.
Proof.
move=> f Hsurj.
have Hcodom : forall y : Point, y \in codom f.
  by move=> y; apply/codomP; have [x Hx] := Hsurj y; exists x.
pose g (y : Point) : Point := iinv (Hcodom y).
have gfK : cancel g f by move=> y; exact: f_iinv.
have /inj_surj_point Hsurj_g : inj g by move=> x y /(congr1 f); rewrite !gfK.
move=> x y.
case: (Hsurj_g x) => x' <-.
case: (Hsurj_g y) => y' <-.
by rewrite !gfK => ->.
Qed.

Lemma surj_bij_point :
  forall f : Point -> Point,
    surj f -> bij f.
Proof.
  intros f Hsurj; split; [apply surj_inj_point; exact Hsurj | exact Hsurj].
Qed.

(** Line can be view as a finite type *)

Definition l2o (l : Line) : 'I_35 :=
  match l with
  | L0  => inord 0
  | L1  => inord 1
  | L2  => inord 2
  | L3  => inord 3
  | L4  => inord 4
  | L5  => inord 5
  | L6  => inord 6
  | L7  => inord 7
  | L8  => inord 8
  | L9  => inord 9
  | L10 => inord 10
  | L11 => inord 11
  | L12 => inord 12
  | L13 => inord 13
  | L14 => inord 14
  | L15 => inord 15
  | L16 => inord 16
  | L17 => inord 17
  | L18 => inord 18
  | L19 => inord 19
  | L20 => inord 20
  | L21 => inord 21
  | L22 => inord 22
  | L23 => inord 23
  | L24 => inord 24
  | L25 => inord 25
  | L26 => inord 26
  | L27 => inord 27
  | L28 => inord 28
  | L29 => inord 29
  | L30 => inord 30
  | L31 => inord 31
  | L32 => inord 32
  | L33 => inord 33
  | L34 => inord 34
  end.

Definition o2l (i : 'I_35) : Line :=
  match val i with
  | 0 => L0
  | 1 => L1
  | 2 => L2
  | 3 => L3
  | 4 => L4
  | 5 => L5
  | 6 => L6
  | 7 => L7
  | 8 => L8
  | 9 => L9
  | 10 => L10
  | 11 => L11
  | 12 => L12
  | 13 => L13
  | 14 => L14
  | 15 => L15
  | 16 => L16
  | 17 => L17
  | 18 => L18
  | 19 => L19
  | 20 => L20
  | 21 => L21
  | 22 => L22
  | 23 => L23
  | 24 => L24
  | 25 => L25
  | 26 => L26
  | 27 => L27
  | 28 => L28
  | 29 => L29
  | 30 => L30
  | 31 => L31
  | 32 => L32
  | 33 => L33
  | 34 => L34
  | _ => L0 end.


Lemma line_ordK : cancel l2o o2l (*  forall p : Line, o2p (p2o p) = p.*).
Proof.
by case; rewrite /o2l /= inordK.
Qed.

Lemma ord_lineK : forall i : 'I_35, l2o (o2l i) = i.
Proof.
move=> x; apply: val_inj; case: x.
by do 35! [ case=> [?|//]; first by rewrite /= inordK ].
Qed.

HB.instance Definition _ := Finite.copy Line (can_type line_ordK). 

Lemma inj_surj_line :
  forall f : Line -> Line,
    inj f -> surj f.
Proof.
move=> f Hinj y.
by exists (invF Hinj y); rewrite f_invF.
Qed.

Lemma surj_inj_line : 
  forall f : Line -> Line,
    surj f -> inj f.
Proof.
move=> f Hsurj.
have Hcodom : forall y : Line, y \in codom f.
  by move=> y; apply/codomP; have [x Hx] := Hsurj y; exists x.
pose g (y : Line) : Line := iinv (Hcodom y).
have gfK : cancel g f by move=> y; exact: f_iinv.
have /inj_surj_line Hsurj_g : inj g by move=> x y /(congr1 f); rewrite !gfK.
move=> x y.
case: (Hsurj_g x) => x' <-.
case: (Hsurj_g y) => y' <-.
by rewrite !gfK => ->.
Qed.

Lemma surj_bij_line :
  forall f : Line -> Line,
    surj f -> bij f.
Proof.
  intros f Hsurj; split; [apply surj_inj_line; exact Hsurj | exact Hsurj].
Qed.
