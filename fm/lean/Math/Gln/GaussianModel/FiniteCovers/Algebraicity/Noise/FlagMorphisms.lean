import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteCarriers
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Shear
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings

namespace Index
variable (I : Index)

abbrev TameLen (f : I → ℝ) : Prop := I.Tame fun i => f i ^ 2 / I.U i
abbrev TinyLen (f : I → ℝ) : Prop := I.Tiny fun i => f i ^ 2 / I.U i

variable {I} {f g : I → ℝ}

private theorem sq_div (f : I → ℝ) : (fun i => f i ^ 2 / I.U i) = fun i => (f i / √(I.U i)) ^ 2 :=
  funext fun i => by rw [div_pow, Real.sq_sqrt (I.U_pos i).le]

private theorem mul_div (f g : I → ℝ) : (fun i => f i * g i / I.U i) = fun i => f i / √(I.U i) * (g i / √(I.U i)) :=
  funext fun i => by rw [div_mul_div_comm, Real.mul_self_sqrt (I.U_pos i).le]

private theorem abs_le {i} {x y : ℝ} (h : |x| ≤ y) : |x ^ 2 / I.U i| ≤ y ^ 2 / I.U i := by
  have := I.U_pos i
  rw [abs_of_nonneg (by positivity), ← sq_abs]
  gcongr

theorem tameLen_iff : I.TameLen f ↔ I.Tame fun i => f i / √(I.U i) := by
  rw [TameLen, sq_div]
  exact ⟨fun h => h.sqrt.of_le (by simp [Real.sqrt_sq_eq_abs]), (·.pow 2)⟩

theorem tinyLen_iff : I.TinyLen f ↔ I.Tiny fun i => f i / √(I.U i) := by
  rw [TinyLen, sq_div]
  exact ⟨.of_sq, fun h => by simpa only [sq] using h.tame.mul_tiny h⟩

theorem tinyLen_zero (I : Index) : I.TinyLen fun _ => 0 := by simpa [TinyLen] using I.tiny_zero
theorem TameLen.of_le (h : I.TameLen g) (le : ∀ᶠ i in I.𝒰, |f i| ≤ g i) : I.TameLen f := Tame.of_le h (le.mono fun _ => abs_le)
theorem TinyLen.of_le (h : I.TinyLen g) (le : ∀ᶠ i in I.𝒰, |f i| ≤ g i) : I.TinyLen f := Tiny.of_le h (le.mono fun _ => abs_le)

theorem TameLen.le (h : I.TameLen g) (k : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ g i) : I.TameLen f :=
  h.of_le (.of_forall fun i => (abs_of_nonneg (k i)).trans_le (le i))

theorem TinyLen.le (h : I.TinyLen g) (k : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ g i) : I.TinyLen f :=
  h.of_le (.of_forall fun i => (abs_of_nonneg (k i)).trans_le (le i))

theorem TameLen.add (h : I.TameLen f) (k : I.TameLen g) : I.TameLen fun i => f i + g i := by
  simpa only [tameLen_iff, add_div] using (tameLen_iff.1 h).add (tameLen_iff.1 k)

theorem TinyLen.add (h : I.TinyLen f) (k : I.TinyLen g) : I.TinyLen fun i => f i + g i := by
  simpa only [tinyLen_iff, add_div] using (tinyLen_iff.1 h).add (tinyLen_iff.1 k)

theorem TameLen.tame_mul (k : I.TameLen g) (h : I.Tame f) : I.TameLen fun i => f i * g i := by
  simpa only [tameLen_iff, mul_div_assoc] using h.mul (tameLen_iff.1 k)

theorem TinyLen.tame_mul (k : I.TinyLen g) (h : I.Tame f) : I.TinyLen fun i => f i * g i := by
  simpa only [tinyLen_iff, mul_div_assoc] using h.mul_tiny (tinyLen_iff.1 k)

theorem TameLen.tiny_mul (k : I.TameLen g) (h : I.Tiny f) : I.TinyLen fun i => f i * g i := by
  simpa only [tinyLen_iff, mul_div_assoc] using h.mul_tame (tameLen_iff.1 k)

theorem TameLen.mul (h : I.TameLen f) (k : I.TameLen g) : I.Tame fun i => f i * g i / I.U i :=
  mul_div f g ▸ (tameLen_iff.1 h).mul (tameLen_iff.1 k)

theorem TinyLen.mul (h : I.TinyLen f) (k : I.TameLen g) : I.Tiny fun i => f i * g i / I.U i :=
  mul_div f g ▸ (tinyLen_iff.1 h).mul_tame (tameLen_iff.1 k)

theorem IsTameRepresentative.of_len {a} {x y : I → ℝ} (s : I.IsTameRepresentative (fun i => x i / I.U i) a) (h : I.TinyLen f) (k : I.TameLen g)
    (le : ∀ i, |y i - x i| ≤ f i * g i) : I.IsTameRepresentative (fun i => y i / I.U i) a :=
  s.of_near (h.mul k) <| .of_forall fun i => by
    rw [← sub_div, abs_div, abs_of_pos (I.U_pos i)]
    exact div_le_div_of_nonneg_right (le i) (I.U_pos i).le

end Index

theorem _root_.FiniteCoverTheory.Shtuka₂.System.abs_len_sub_le (S : System) {Ω : Type} (x y : S.Flag Ω) : |GaussianFoundations.Flag.mean x - GaussianFoundations.Flag.mean y| ≤ dist x y := by
  have : ‖(GaussianFoundations.Flag.const 1 : S.Flag Ω)‖ = 1 := (pow_eq_one_iff_of_nonneg (GaussianFoundations.Flag.norm_nonneg _) two_ne_zero).1 ((size_sq_anchor 1).trans (by simp))
  simpa [this] using abs_pair_sub_left x y (GaussianFoundations.Flag.const 1)

structure Fibre (I : Index) where
  S : I → System
  exact (i) : (S i).Exact
  slices (i) : Slices (S i)

abbrev Ground.generic {G : Type} (W : Ground G) (I : Index) : Fibre I := ⟨fun _ => W.toSystem, fun _ => W.exact, fun _ => W.slices⟩

namespace Fibre
open DivisibilityMarkings.Index (TameLen TinyLen)
variable {I : Index} (φ : Fibre I) {Ω Ω' Ω'' : Space I} {A B : FinAb I}

abbrev Seq (Ω : Space I) := ∀ i, (φ.S i).Flag (Ω i)

structure Tame (y : φ.Seq Ω) : Prop where
  size : I.Tame fun i => ‖y i‖ ^ 2 / I.U i
  len : I.Tiny fun i => GaussianFoundations.Flag.mean (y i) ^ 2 / I.U i

def Near (y z : φ.Seq Ω) : Prop := I.Tiny fun i => dist (y i) (z i) ^ 2 / I.U i

section
variable {φ} {x y z : φ.Seq Ω}

theorem Near.of_le {f} (h : I.TinyLen f) (le : ∀ i, dist (y i) (z i) ≤ f i) : φ.Near y z := h.le (fun _ => dist_nonneg) le
theorem Near.of_eq (h : ∀ᶠ i in I.𝒰, y i = z i) : φ.Near y z := I.tinyLen_zero.of_le (h.mono fun i h => by simp [h])
theorem Near.symm (h : φ.Near y z) : φ.Near z y := .of_le h fun _ => (dist_comm ..).le
theorem Near.trans (h : φ.Near x y) (k : φ.Near y z) : φ.Near x z := .of_le (TinyLen.add h k) fun _ => dist_triangle ..

theorem Tame.of_near (h : φ.Tame y) (k : φ.Near z y) : φ.Tame z :=
  ⟨(TameLen.add (DivisibilityMarkings.Index.Tiny.tame k) h.size).le (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun _ => size_triangle ..,
    (TinyLen.add k (TinyLen.of_le (g := fun i => |GaussianFoundations.Flag.mean (y i)|) (f := fun i => |GaussianFoundations.Flag.mean (y i)|)
      (by simpa [TinyLen] using h.len) (by simp))).of_le <| .of_forall fun i => by
        linarith [(φ.S i).abs_len_sub_le (z i) (y i), abs_sub_abs_le_abs_sub (GaussianFoundations.Flag.mean (z i)) (GaussianFoundations.Flag.mean (y i))]⟩

end

theorem tame_zero : φ.Tame (Ω := Ω) fun _ => 0 := ⟨by simpa using I.tame_const 0, by simpa using I.tiny_zero⟩

def Flag (Ω : Space I) : Type := Quot fun y z : {y : φ.Seq Ω // φ.Tame y} => φ.Near y.1 z.1

variable {φ} in
def Flag.out (Y : φ.Flag Ω) : φ.Seq Ω := (Quot.out Y).1

variable {φ} in
structure Flag.RepresentsFlag (Y : φ.Flag Ω) (y : φ.Seq Ω) : Prop where
  near : φ.Near Y.out y

instance : Zero (φ.Flag Ω) := ⟨Quot.mk _ ⟨fun _ => 0, φ.tame_zero⟩⟩

open Classical in
def cls (Ω : Space I) (y : φ.Seq Ω) : φ.Flag Ω := if h : φ.Tame y then Quot.mk _ ⟨y, h⟩ else 0

def one (Ω : Space I) (b : I.K) : φ.Flag Ω := φ.cls Ω fun i => (φ.S i).whole (Ω i) (-b.out i)

def quot (H : ∀ i, AddSubgroup (A i)) : φ.Flag A := φ.cls A fun i => (φ.S i).quot (H i)

variable {φ}

private theorem is_mk (y : {y : φ.Seq Ω // φ.Tame y}) : Flag.RepresentsFlag (Quot.mk _ y) y.1 :=
  ⟨(Equivalence.eqvGen_iff (r := fun y z : {y : φ.Seq Ω // φ.Tame y} => φ.Near y.1 z.1)
    ⟨fun _ => .of_eq (by simp), .symm, .trans⟩).1 (Quot.eqvGen_exact (Quot.out_eq _))⟩

theorem Tame.is {y : φ.Seq Ω} (h : φ.Tame y) : (φ.cls Ω y).RepresentsFlag y := by
  rw [show φ.cls Ω y = Quot.mk _ ⟨y, h⟩ from dite_eq_left h]
  exact is_mk _

theorem tame_whole {b : I → ℝ} (h : I.Tame b) : φ.Tame fun i => (φ.S i).whole (Ω i) (b i) :=
  ⟨by simpa only [System.size_whole_sq, mul_div_assoc] using (h.pow 2).mul Ω.tame, by simpa using I.tiny_zero⟩

theorem tame_read {q : ∀ i, Setoid (Ω i)} (h : ∀ i, IsEquipartitionReading (q i)) : φ.Tame fun i => (φ.S i).read (q i) := by
  refine ⟨Ω.tame.of_le (.of_forall fun i => ?_), by simpa [System.len_read _ (h _)] using I.tiny_zero⟩
  have := I.U_pos i
  have : Nonempty (Quotient (q i)) := .map (.mk _) inferInstance
  rw [abs_of_nonneg (by positivity), System.size_read_sq _ (h i), (h i).ent_eq]
  gcongr
  exacts [mod_cast Nat.card_pos, Nat.card_le_card_of_surjective _ Quotient.mk_surjective]

theorem is_quot (H : ∀ i, AddSubgroup (A i)) : (φ.quot H).RepresentsFlag fun i => (φ.S i).quot (H i) :=
  (tame_read fun _ => isReading_leftRel _).is

theorem is_one {b : I → ℝ} {c} (h : I.IsTameRepresentative b c) : (φ.one Ω c).RepresentsFlag fun i => (φ.S i).whole (Ω i) (-b i) := by
  refine ⟨(tame_whole c.is_out.tame.neg).is.near.trans ?_⟩
  have := ((c.is_out.neg.sub h.neg).pow 2).mul Ω.tame.is
  rw [sub_self, zero_pow two_ne_zero, zero_mul, DivisibilityMarkings.Index.is_zero_iff] at this
  simpa [Near, Spaces.whole, System.dist_chart_sq _ isChart_bot, mul_div_assoc] using this

namespace Flag

instance instAdd : Add (φ.Flag Ω) := ⟨fun Y Z => φ.cls Ω fun i => (Y.out i + Z.out i : GaussianFoundations.Flag _)⟩

instance : SMul I.K (φ.Flag Ω) := ⟨fun t Y => φ.cls Ω fun i => ((t.out i : ℝ) • Y.out i : GaussianFoundations.Flag _)⟩

def move (Y : φ.Flag Ω) (e : ∀ i, Ω i ≃ Ω' i) : φ.Flag Ω' := φ.cls Ω' fun i => (φ.S i).move (e i) (Y.out i)
def oplus (Y : φ.Flag Ω) (Z : φ.Flag Ω') : φ.Flag (Ω.prod Ω') := φ.cls _ fun i => (φ.S i).oplus (Y.out i) (Z.out i)
def slice (V : φ.Flag (Ω.prod Ω')) : φ.Flag Ω := φ.cls Ω fun i => (φ.slices i).slice (V.out i)
protected def pair (Y Z : φ.Flag Ω) : I.K := I.st fun i => GaussianFoundations.Flag.pair (Y.out i) (Z.out i) / I.U i

def sqDist₂ (Y Z : φ.Flag Ω) : I.K := Y.pair Y + Z.pair Z - 2 * Y.pair Z

variable {Y Z : φ.Flag Ω} {Y' Z' : φ.Flag Ω'} {y z : φ.Seq Ω} {y' : φ.Seq Ω'}

theorem is_out (Y : φ.Flag Ω) : Y.RepresentsFlag Y.out := ⟨.of_eq (by simp)⟩
theorem is_zero : (0 : φ.Flag Ω).RepresentsFlag fun _ => 0 := is_mk _
theorem RepresentsFlag.tame (h : Y.RepresentsFlag y) : φ.Tame y := (Quot.out Y).2.of_near h.near.symm
theorem RepresentsFlag.of_near (h : Y.RepresentsFlag y) (k : φ.Near y z) : Y.RepresentsFlag z := ⟨h.near.trans k⟩
theorem RepresentsFlag.congr (h : Y.RepresentsFlag y) (k : ∀ᶠ i in I.𝒰, y i = z i) : Y.RepresentsFlag z := h.of_near (.of_eq k)

theorem RepresentsFlag.eq_iff (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag z) : Y = Z ↔ φ.Near y z :=
  ⟨fun e => h.near.symm.trans (e ▸ k.near), fun e =>
    (Quot.out_eq Y).symm.trans (.trans (Quot.sound ((h.near.trans e).trans k.near.symm)) (Quot.out_eq Z))⟩

theorem RepresentsFlag.eq (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag z) (e : ∀ i, y i = z i) : Y = Z := (h.eq_iff k).2 (.of_eq (.of_forall e))
theorem RepresentsFlag.unique (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag y) : Y = Z := h.eq k fun _ => rfl

instance : Plots I (φ.Flag Ω) where
  IsPlot {J} Y := ∃ y : ∀ i, J i → (φ.S i).Flag (Ω i), ∀ j : I.Seq J, (Y j).RepresentsFlag fun i => y i (j i)
  const Y := ⟨fun i _ => Y.out i, fun _ => Y.is_out⟩
  comp f e := fun ⟨y, h⟩ => ⟨fun i j => y i (f i j), fun j => (h _).congr ((e j).mono fun i => congrArg (y i))⟩

theorem RepresentsFlag.add (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag z) : (Y + Z).RepresentsFlag fun i => (y i + z i) := by
  have a := Y.is_out.tame
  have b := Z.is_out.tame
  refine (Tame.is ⟨(TameLen.add a.size b.size).le (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun i => ?_, ?_⟩).of_near
    (.of_le (TinyLen.add h.near k.near) fun _ => dist_coneAdd_le₂ ..)
  · simpa [FiniteCoverTheory.Flags.norm_eq_dist] using dist_coneAdd_le₂ (Y.out i) (Z.out i) 0 0
  · simpa [TinyLen] using TinyLen.add a.len b.len

theorem RepresentsFlag.smul {t c} (k : I.IsTameRepresentative t c) (h : Y.RepresentsFlag y) : (c • Y).RepresentsFlag fun i => ((t i : ℝ) • y i) := by
  have a := Y.is_out.tame
  have m := c.is_out.max I.is_zero
  refine ((Tame.is ⟨(TameLen.tame_mul a.size m.tame).le (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun i => ?_, ?_⟩).of_near
    (.of_le (TinyLen.tame_mul h.near m.tame) fun _ => (dist_dil_all ..).le)).of_near
    (.of_le (TameLen.tiny_mul h.tame.size (m.tiny_sub (k.max I.is_zero)).abs) fun _ => (dist_dil_self_all ..).le)
  · simpa [FiniteCoverTheory.Flags.norm_eq_dist] using (dist_dil_all (c.out i) (Y.out i) 0).le
  · simpa only [TinyLen, ← GaussianFoundations.Flag.mean_smul _ (le_max_right _ _), GaussianFoundations.Flag.smul_max] using TinyLen.tame_mul a.len m.tame

theorem RepresentsFlag.move (h : Y.RepresentsFlag y) (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).RepresentsFlag fun i => (φ.S i).move (e i) (y i) :=
  (Tame.is ⟨by simpa using Y.is_out.tame.size, by simpa using Y.is_out.tame.len⟩).of_near (.of_le h.near (by simp))

theorem RepresentsFlag.oplus (h : Y.RepresentsFlag y) (k : Y'.RepresentsFlag y') : (Y.oplus Y').RepresentsFlag fun i => (φ.S i).oplus (y i) (y' i) := by
  have a := Y.is_out.tame
  have b := Y'.is_out.tame
  refine (Tame.is ⟨(TameLen.add a.size b.size).le (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun i => ?_, ?_⟩).of_near
    (.of_le (TinyLen.add h.near k.near) fun i => (φ.S i).dist_oplus_le ..)
  · simpa [FiniteCoverTheory.Flags.norm_eq_dist] using (φ.S i).dist_oplus_le (Y.out i) 0 (Y'.out i) 0
  · simpa [TinyLen] using TinyLen.add a.len b.len

theorem RepresentsFlag.slice {V : φ.Flag (Ω.prod Ω')} {v} (h : V.RepresentsFlag v) : V.slice.RepresentsFlag fun i => (φ.slices i).slice (v i) := by
  refine (Tame.is ⟨TameLen.le V.is_out.tame.size (fun _ => GaussianFoundations.Flag.norm_nonneg _) fun i => ?_, ?_⟩).of_near
    (.of_le h.near fun i => (φ.slices i).dist_slice ..)
  · have := (φ.slices i).dist_slice (V.out i) ((φ.S i).oplus 0 0)
    rw [Slices.slice_oplus] at this
    simpa [FiniteCoverTheory.Flags.norm_eq_dist] using this
  · simpa only [Slices.len_slice] using V.is_out.tame.len

protected theorem RepresentsFlag.pair (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag z) : I.IsTameRepresentative (fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) (Y.pair Z) := by
  have t : I.Tame fun i => GaussianFoundations.Flag.pair (Y.out i) (Z.out i) / I.U i :=
    (TameLen.mul Y.is_out.tame.size Z.is_out.tame.size).of_le <| .of_forall fun i => by
      rw [abs_div, abs_of_pos (I.U_pos i)]
      exact div_le_div_of_nonneg_right (by simpa [FiniteCoverTheory.Flags.norm_eq_dist] using abs_pair_sub_left (Y.out i) 0 (Z.out i)) (I.U_pos i).le
  refine (t.is.of_len h.near.symm Z.is_out.tame.size fun _ => abs_pair_sub_left ..).of_len k.near.symm h.tame.size fun i => ?_
  simpa only [GaussianFoundations.Flag.pair_comm (y i)] using abs_pair_sub_left (z i) (Z.out i) (y i)

theorem RepresentsFlag.size (h : Y.RepresentsFlag y) : I.IsTameRepresentative (fun i => ‖y i‖ ^ 2 / I.U i) (Y.pair Y) := by simpa using h.pair h

theorem RepresentsFlag.representsFlag_sqDist (h : Y.RepresentsFlag y) (k : Z.RepresentsFlag z) : I.IsTameRepresentative (fun i => dist (y i) (z i) ^ 2 / I.U i) (Y.sqDist₂ Z) :=
  ((h.size.add k.size).sub ((I.is_ofNat 2).mul (h.pair k))).congr (.of_forall fun i => by rw [pair_eq]; ring)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Index.K.is_abs {a : I.K} (h : 0 ≤ a) : I.IsTameRepresentative (fun i => |a.out i|) a := by
  simpa only [abs_of_nonneg h] using a.is_out.abs

theorem pair_comm (Y Z : φ.Flag Ω) : Y.pair Z = Z.pair Y := by simp only [Flag.pair, GaussianFoundations.Flag.pair_comm]

theorem sqDist_nonneg₂ (Y Z : φ.Flag Ω) : 0 ≤ Y.sqDist₂ Z :=
  I.is_zero.le (Y.is_out.representsFlag_sqDist Z.is_out) (.of_forall fun i => div_nonneg (sq_nonneg _) (I.U_pos i).le)

theorem eq_of_sqDist_nonpos (h : Y.sqDist₂ Z ≤ 0) : Y = Z :=
  (Y.is_out.eq_iff Z.is_out).2 (DivisibilityMarkings.Index.is_zero_iff.1 (h.antisymm (sqDist_nonneg₂ Y Z) ▸ Y.is_out.representsFlag_sqDist Z.is_out))

theorem eq_of_pair (h : Y.pair Y + Z.pair Z ≤ 2 * Y.pair Z) : Y = Z := eq_of_sqDist_nonpos (sub_nonpos.2 h)

theorem le_pair_add (X Y Z : φ.Flag Ω) : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  ((X.is_out.pair Z.is_out).add (Y.is_out.pair Z.is_out)).le ((X.is_out.add Y.is_out).pair Z.is_out) <| .of_forall fun i => by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (GaussianFoundations.Flag.le_pair_add_left ..) (I.U_pos i).le

theorem pair_add_self (Y Z : φ.Flag Ω) : (Y + Z).pair Y = Y.pair Y + Z.pair Y :=
  ((Y.is_out.add Z.is_out).pair Y.is_out).unique (Y.is_out.size.add (Z.is_out.pair Y.is_out)) <| .of_forall fun i => by
    rw [GaussianFoundations.Flag.pair_add_self, add_div, GaussianFoundations.Flag.pair_comm]

theorem pair_smul {t : I.K} (h : 0 ≤ t) (Y Z : φ.Flag Ω) : (t • Y).pair Z = t * Y.pair Z :=
  ((Y.is_out.smul (t.is_abs h)).pair Z.is_out).unique ((t.is_abs h).mul (Y.is_out.pair Z.is_out)) <| .of_forall fun i => by
    rw [GaussianFoundations.Flag.pair_smul_left _ _ (abs_nonneg _), mul_div_assoc]

@[simp] theorem pair_move (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).pair (Z.move e) = Y.pair Z :=
  ((Y.is_out.move e).pair (Z.is_out.move e)).unique (Y.is_out.pair Z.is_out) (by simp)

theorem RepresentsFlag.len_mul (h : Y.RepresentsFlag y) (k : Y'.RepresentsFlag y') : I.IsTameRepresentative (fun i => GaussianFoundations.Flag.mean (y i) * GaussianFoundations.Flag.mean (y' i) / I.U i) 0 :=
  DivisibilityMarkings.Index.is_zero_iff.2 (TinyLen.mul h.tame.len k.tame.len.tame)

@[simp] theorem pair_oplus : (Y.oplus Y').pair (Z.oplus Z') = Y.pair Z + Y'.pair Z' := by
  simpa using ((Y.is_out.oplus Y'.is_out).pair (Z.is_out.oplus Z'.is_out)).unique ((((Y.is_out.pair Z.is_out).add
    (Y'.is_out.pair Z'.is_out)).add (Y.is_out.len_mul Z'.is_out)).add (Y'.is_out.len_mul Z.is_out))
    (.of_forall fun i => by simp only [(φ.S i).pair_oplus _ _ _ _ (φ.exact i), add_div])

@[simp] theorem pair_one (a b : I.K) : (φ.one Ω a).pair (φ.one Ω b) = a * b * Ω.size :=
  ((is_one a.is_out).pair (is_one b.is_out)).unique ((a.is_out.mul b.is_out).mul Ω.tame.is)
    (by simp [System.pair_whole, mul_div_assoc])

instance : AddCommMagma (φ.Flag Ω) where add_comm Y Z := (Y.is_out.add Z.is_out).eq (Z.is_out.add Y.is_out) fun _ => add_comm ..

instance : AddZeroClass (φ.Flag Ω) where
  zero_add Y := (is_zero.add Y.is_out).eq Y.is_out (by simp)
  add_zero Y := (Y.is_out.add is_zero).eq Y.is_out (by simp)

section
variable {a b : I.K} {e : ∀ i, Ω i ≃ Ω' i} {X : φ.Flag Ω}

@[simp] protected theorem smul_zero : a • (0 : φ.Flag Ω) = 0 := (is_zero.smul a.is_out).eq is_zero (by simp)
@[simp] protected theorem zero_smul : (0 : I.K) • Y = 0 := (Y.is_out.smul I.is_zero).eq is_zero (by simp)
@[simp] protected theorem one_smul : (1 : I.K) • Y = Y := (Y.is_out.smul I.is_one).eq Y.is_out (by simp)
theorem max_smul : max a 0 • Y = a • Y := (Y.is_out.smul (a.is_out.max I.is_zero)).eq (Y.is_out.smul a.is_out) (by simp [GaussianFoundations.Flag.smul_max])
theorem smul_nonpos (h : a ≤ 0) : a • Y = 0 := by rw [← max_smul, max_eq_right h, Flag.zero_smul]

protected theorem smul_smul (h : 0 ≤ a) : a • b • Y = (a * b) • Y := by
  rcases le_total b 0 with k | k
  · rw [smul_nonpos k, smul_nonpos (mul_nonpos_of_nonneg_of_nonpos h k), Flag.smul_zero]
  · exact ((Y.is_out.smul (b.is_abs k)).smul (a.is_abs h)).eq (Y.is_out.smul ((a.is_abs h).mul (b.is_abs k)))
      fun _ => GaussianFoundations.Flag.smul_smul _ (abs_nonneg _) (abs_nonneg _)

protected theorem smul_add : a • (Y + Z) = a • Y + a • Z :=
  ((Y.is_out.add Z.is_out).smul a.is_out).eq ((Y.is_out.smul a.is_out).add (Z.is_out.smul a.is_out)) fun _ => flag_smul_add ..

protected theorem add_smul (h : 0 ≤ a) (k : 0 ≤ b) : (a + b) • Y = a • Y + b • Y :=
  (Y.is_out.smul ((a.is_abs h).add (b.is_abs k))).eq ((Y.is_out.smul (a.is_abs h)).add (Y.is_out.smul (b.is_abs k)))
    fun _ => GaussianFoundations.Flag.add_smul _ (abs_nonneg _) (abs_nonneg _)

@[simp] theorem one_zero : φ.one Ω 0 = 0 := (is_one I.is_zero).eq is_zero (by simp)

@[simp] theorem one_add_one : φ.one Ω a + φ.one Ω b = φ.one Ω (a + b) :=
  ((is_one a.is_out).add (is_one b.is_out)).eq (is_one (a.is_out.add b.is_out)) fun _ => by rw [System.whole_add_whole, neg_add]

theorem smul_one (h : 0 ≤ a) : a • φ.one Ω b = φ.one Ω (a * b) :=
  ((is_one b.is_out).smul (a.is_abs h)).eq (is_one ((a.is_abs h).mul b.is_out)) fun _ => by
    rw [System.dil_whole _ _ (abs_nonneg _), mul_neg]

@[simp] theorem move_refl : (Y.move fun _ => .refl _) = Y := (Y.is_out.move _).eq Y.is_out (by simp)

theorem move_move (e' : ∀ i, Ω' i ≃ Ω'' i) : (Y.move e).move e' = Y.move fun i => (e i).trans (e' i) :=
  ((Y.is_out.move _).move _).eq (Y.is_out.move _) fun _ => System.move_move ..

theorem move_congr {e' : ∀ i, Ω i ≃ Ω' i} (h : ∀ᶠ i in I.𝒰, ∀ x, e i x = e' i x) : Y.move e = Y.move e' :=
  ((Y.is_out.move e).congr (h.mono fun i h => by rw [Equiv.ext h])).unique (Y.is_out.move e')

@[simp] theorem move_zero : (0 : φ.Flag Ω).move e = 0 := (is_zero.move _).eq is_zero (by simp)
@[simp] theorem move_one : (φ.one Ω b).move e = φ.one Ω' b := ((is_one b.is_out).move _).eq (is_one b.is_out) (by simp)

theorem move_add : (Y + Z).move e = Y.move e + Z.move e :=
  ((Y.is_out.add Z.is_out).move _).eq ((Y.is_out.move _).add (Z.is_out.move _)) fun _ => System.move_add₂ ..

theorem move_smul : (a • Y).move e = a • Y.move e :=
  ((Y.is_out.smul a.is_out).move _).eq ((Y.is_out.move _).smul a.is_out) fun _ => System.move_dil ..

theorem move_oplus {Γ Γ' : Space I} (e : ∀ i, Ω i ≃ Γ i) (e' : ∀ i, Ω' i ≃ Γ' i) :
    (Y.oplus Y').move (Ω' := Γ.prod Γ') (fun i => (e i).prodCongr (e' i)) = (Y.move e).oplus (Y'.move e') :=
  ((Y.is_out.oplus Y'.is_out).move _).eq ((Y.is_out.move _).oplus (Y'.is_out.move _)) fun _ => System.move_oplus ..

theorem oplus_comm : (Y.oplus Y').move (Ω' := Ω'.prod Ω) (fun _ => .prodComm _ _) = Y'.oplus Y :=
  ((Y.is_out.oplus Y'.is_out).move _).eq (Y'.is_out.oplus Y.is_out) fun _ => System.oplus_comm ..

theorem oplus_assoc {W : φ.Flag Ω''} :
    ((Y.oplus Y').oplus W).move (Ω' := Ω.prod (Ω'.prod Ω'')) (fun _ => .prodAssoc _ _ _) = Y.oplus (Y'.oplus W) :=
  (((Y.is_out.oplus Y'.is_out).oplus W.is_out).move _).eq (Y.is_out.oplus (Y'.is_out.oplus W.is_out))
    fun i => (φ.S i).oplus_assoc _ _ (φ.exact i) _

theorem oplus_oplus_comm {Γ Γ' : Space I} {W : φ.Flag Γ} {W' : φ.Flag Γ'} :
    ((Y.oplus Y').oplus (W.oplus W')).move (Ω' := (Ω.prod Γ).prod (Ω'.prod Γ')) (fun _ => .prodProdProdComm _ _ _ _) =
      (Y.oplus W).oplus (Y'.oplus W') :=
  (((Y.is_out.oplus Y'.is_out).oplus (W.is_out.oplus W'.is_out)).move _).eq
    ((Y.is_out.oplus W.is_out).oplus (Y'.is_out.oplus W'.is_out)) fun i => (φ.S i).oplus_oplus_comm _ _ (φ.exact i) _ _

theorem smul_oplus : a • Y.oplus Y' = (a • Y).oplus (a • Y') :=
  ((Y.is_out.oplus Y'.is_out).smul a.is_out).eq ((Y.is_out.smul a.is_out).oplus (Y'.is_out.smul a.is_out))
    fun _ => System.dil_oplus ..

theorem oplus_add_oplus : Y.oplus Y' + Z.oplus Z' = (Y + Z).oplus (Y' + Z') :=
  ((Y.is_out.oplus Y'.is_out).add (Z.is_out.oplus Z'.is_out)).eq ((Y.is_out.add Z.is_out).oplus (Y'.is_out.add Z'.is_out))
    fun i => (φ.S i).oplus_add_oplus₂ _ _ _ _ (φ.exact i)

@[simp] theorem zero_oplus_zero : (0 : φ.Flag Ω).oplus (0 : φ.Flag Ω') = 0 := (is_zero.oplus is_zero).eq is_zero (by simp)

@[simp] theorem one_oplus_one : (φ.one Ω b).oplus (φ.one Ω' b) = φ.one _ b :=
  ((is_one b.is_out).oplus (is_one b.is_out)).eq (is_one b.is_out) (by simp)

@[simp] theorem pair_zero : Y.pair 0 = 0 := (Y.is_out.pair is_zero).unique I.is_zero (by simp)
@[simp] theorem zero_pair : Flag.pair 0 Y = 0 := by rw [pair_comm, pair_zero]
theorem pair_self_nonneg (Y : φ.Flag Ω) : 0 ≤ Y.pair Y := by simpa [sqDist₂] using sqDist_nonneg₂ Y 0
theorem pair_smul_right (h : 0 ≤ a) (Y Z : φ.Flag Ω) : Y.pair (a • Z) = a * Y.pair Z := by rw [pair_comm, pair_smul h, pair_comm]

theorem pair_add_add (Y Z : φ.Flag Ω) : (Y + Z).pair (Y + Z) = Y.pair Y + Z.pair Z + 2 * Y.pair Z :=
  (Y.is_out.add Z.is_out).size.unique ((Y.is_out.size.add Z.is_out.size).add ((I.is_ofNat 2).mul (Y.is_out.pair Z.is_out)))
    (.of_forall fun i => by rw [GaussianFoundations.Flag.norm_add_sq]; ring)

theorem pair_sub_sq_le (Y Z X : φ.Flag Ω) : (Y.pair X - Z.pair X) ^ 2 ≤ Y.sqDist₂ Z * X.pair X :=
  (((Y.is_out.pair X.is_out).sub (Z.is_out.pair X.is_out)).pow 2).le ((Y.is_out.representsFlag_sqDist Z.is_out).mul X.is_out.size) <|
    .of_forall fun i => by
      rw [← sub_div, div_pow, div_mul_div_comm, ← sq, ← mul_pow, ← sq_abs]
      gcongr
      exact abs_pair_sub_left ..

@[simp] theorem sqDist_self : Y.sqDist₂ Y = 0 := by rw [sqDist₂]; ring
theorem sqDist_comm (Y Z : φ.Flag Ω) : Y.sqDist₂ Z = Z.sqDist₂ Y := by rw [sqDist₂, sqDist₂, pair_comm Y Z, add_comm]

theorem sqDist_le_two_mul_add (X Y Z : φ.Flag Ω) : X.sqDist₂ Z ≤ 2 * (X.sqDist₂ Y + Y.sqDist₂ Z) :=
  (X.is_out.representsFlag_sqDist Z.is_out).le ((I.is_ofNat 2).mul ((X.is_out.representsFlag_sqDist Y.is_out).add (Y.is_out.representsFlag_sqDist Z.is_out))) <| .of_forall fun i => by
    have := I.U_pos i
    grw [← add_div, ← mul_div_assoc, dist_triangle (X.out i) (Y.out i) (Z.out i), add_sq_le]

@[simp] theorem sqDist_move : (Y.move e).sqDist₂ (Z.move e) = Y.sqDist₂ Z := by simp [sqDist₂]
@[simp] theorem sqDist_oplus : (Y.oplus Y').sqDist₂ (Z.oplus Z') = Y.sqDist₂ Z + Y'.sqDist₂ Z' := by simp only [sqDist₂, pair_oplus]; ring

theorem sqDist_add_le (Y Z X : φ.Flag Ω) : (Y + X).sqDist₂ (Z + X) ≤ Y.sqDist₂ Z :=
  ((Y.is_out.add X.is_out).representsFlag_sqDist (Z.is_out.add X.is_out)).le (Y.is_out.representsFlag_sqDist Z.is_out) <| .of_forall fun i => by
    have := I.U_pos i
    grw [dist_coneAdd_le₂, dist_self, add_zero]

@[simp] theorem move_inj : Y.move e = Z.move e ↔ Y = Z :=
  ⟨fun h => eq_of_sqDist_nonpos (by rw [← sqDist_move (e := e), h, sqDist_self]), congrArg (move · e)⟩

@[simp] theorem oplus_inj : Y.oplus Y' = Z.oplus Z' ↔ Y = Z ∧ Y' = Z' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have : Y.sqDist₂ Z + Y'.sqDist₂ Z' = 0 := by rw [← sqDist_oplus, h, sqDist_self]
  exact ⟨eq_of_sqDist_nonpos (by linarith [sqDist_nonneg₂ Y' Z']), eq_of_sqDist_nonpos (by linarith [sqDist_nonneg₂ Y Z])⟩

@[simp] theorem slice_oplus : (Y.oplus Y').slice = Y :=
  ((Y.is_out.oplus Y'.is_out).slice.eq_iff Y.is_out).2 <| Y'.is_out.tame.len.mono <| .of_forall fun i => by
    have a := GaussianFoundations.Flag.norm_shift_sq (Y.out i) (GaussianFoundations.Flag.mean (Y'.out i))
    have b := GaussianFoundations.Flag.pair_shift_left (Y.out i) (Y.out i) (GaussianFoundations.Flag.mean (Y'.out i))
    rw [System.rate_eq] at a
    rw [pair_eq, pair_eq, dist_self] at b
    dsimp only
    rw [Slices.slice_oplus, show dist _ _ ^ 2 = GaussianFoundations.Flag.mean (Y'.out i) ^ 2 by linarith]

theorem slice_prod {Γ Γ' : Space I} (V : φ.Flag (Ω.prod Ω')) (W : φ.Flag (Γ.prod Γ')) :
    ((V.oplus W).move (Ω' := (Ω.prod Γ).prod (Ω'.prod Γ')) fun _ => .prodProdProdComm _ _ _ _).slice = V.slice.oplus W.slice :=
  ((V.is_out.oplus W.is_out).move _).slice.eq (V.is_out.slice.oplus W.is_out.slice) fun _ => Slices.slice_prod ..

theorem add_add_cancel {E E' : φ.Flag Ω} (h : E + E' = 0) (k : 0 ≤ Y.pair E + Y.pair E') : Y + E + E' = Y := by
  have a := pair_add_self E E'
  have b := pair_add_self E' E
  have c := le_pair_add E E' (Y + E)
  have d := pair_add_self E Y
  rw [add_comm E', h, zero_pair, pair_comm E E'] at b
  rw [add_comm E] at d
  rw [h, zero_pair] at a c
  rw [pair_comm E, pair_comm E'] at c
  refine eq_of_pair ?_
  rw [pair_add_add, pair_add_add]
  linarith [le_pair_add (Y + E) E' Y, le_pair_add Y E Y, pair_comm E Y, pair_comm E' Y]

end

section
variable {T : Type*} [Plots I T] {Y Z : T → φ.Flag Ω} {Y' : T → φ.Flag Ω'} {t : T → I.K}

@[fun_prop] theorem internal_pair (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).pair (Z x) :=
  ⟨fun p => let ⟨y, h⟩ := h.plot p; let ⟨z, k⟩ := k.plot p; ⟨fun i j => GaussianFoundations.Flag.pair (y i j) (z i j) / I.U i, fun j => (h j).pair (k j)⟩⟩

@[fun_prop] theorem internal_sqDist (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).sqDist₂ (Z x) := by
  unfold sqDist₂; fun_prop

@[fun_prop] theorem internal_add (h : Internal Y) (k : Internal Z) : Internal fun x => Y x + Z x :=
  ⟨fun p => let ⟨y, h⟩ := h.plot p; let ⟨z, k⟩ := k.plot p; ⟨fun i j => (y i j + z i j), fun j => (h j).add (k j)⟩⟩

@[fun_prop] theorem internal_smul (h : Internal t) (k : Internal Y) : Internal fun x => t x • Y x :=
  ⟨fun p => let ⟨t, h⟩ := h.plot p; let ⟨y, k⟩ := k.plot p; ⟨fun i j => ((t i j : ℝ) • y i j), fun j => (k j).smul (h j)⟩⟩

@[fun_prop] theorem internal_one (h : Internal t) : Internal fun x => φ.one Ω (t x) :=
  ⟨fun p => let ⟨t, h⟩ := h.plot p; ⟨fun i j => (φ.S i).whole _ (-t i j), fun j => is_one (h j)⟩⟩

@[fun_prop] theorem internal_oplus (h : Internal Y) (k : Internal Y') : Internal fun x => (Y x).oplus (Y' x) :=
  ⟨fun p => let ⟨y, h⟩ := h.plot p; let ⟨z, k⟩ := k.plot p; ⟨fun i j => (φ.S i).oplus (y i j) (z i j), fun j => (h j).oplus (k j)⟩⟩

theorem internal_move {e : T → ∀ i, Ω i ≃ Ω' i} (h : Internal Y) (k : Indexed e) : Internal fun x => (Y x).move (e x) :=
  ⟨fun p => let ⟨y, h⟩ := h.plot p; let ⟨g, k⟩ := k.plot p
    ⟨fun i j => (φ.S i).move (g i j) (y i j), fun j => ((h j).move _).congr ((k j).mono fun i k => by rw [k])⟩⟩

end

def Mor (f : ∀ i, Ω i → A i) (Y : φ.Flag Ω) (Z : φ.Flag A) : Prop :=
  (Y.oplus Z).move (Ω' := Ω.prod A) (fun i => gate (f i)) = Y.oplus Z

variable {f g : ∀ i, Ω i → A i} {V V' : φ.Flag A}

theorem RepresentsFlag.mor_iff {v} (h : Y.RepresentsFlag y) (k : V.RepresentsFlag v) :
    Mor f Y V ↔ I.Tiny fun i => (φ.S i).sheared (f i) (y i) (v i) ^ 2 / I.U i := ((h.oplus k).move _).eq_iff (h.oplus k)

theorem Mor.tiny (h : Mor f Y V) : I.TinyLen fun i => (φ.S i).sheared (f i) (Y.out i) (V.out i) := (Y.is_out.mor_iff V.is_out).1 h

theorem RepresentsFlag.mor {v e} (h : Y.RepresentsFlag y) (k : V.RepresentsFlag v) (t : I.TinyLen e) (le : ∀ i, (φ.S i).sheared (f i) (y i) (v i) ≤ e i) : Mor f Y V :=
  (h.mor_iff k).2 (t.le (fun _ => dist_nonneg) le)

theorem mor_zero : Mor (fun _ _ => 0) Y V := Y.is_out.mor V.is_out I.tinyLen_zero (by simp)

theorem mor_one {a b : I.K} (f : ∀ i, Ω i → A i) (h : a ≤ b) : Mor f (φ.one Ω a) (φ.one A b) :=
  (is_one a.is_out).mor (is_one (max_eq_right h ▸ a.is_out.max b.is_out)) I.tinyLen_zero fun _ =>
    (System.sheared_whole _ _ (neg_le_neg (le_max_left ..))).le

theorem mor_quot {H : ∀ i, AddSubgroup (A i)} {H' : ∀ i, AddSubgroup (B i)} (f : A.Hom B) (h : ∀ i, ∀ x ∈ H i, f i x ∈ H' i) :
    Mor (fun i => f i) (φ.quot H) (φ.quot H') :=
  (is_quot H).mor (is_quot H') I.tinyLen_zero fun i => (System.sheared_quot _ (h i)).le

theorem Mor.congr (h : Mor f Y V) (e : ∀ᶠ i in I.𝒰, ∀ x, f i x = g i x) : Mor g Y V :=
  (move_congr (e.mono fun i e x => by simp [e])).trans h

theorem Mor.add (h : Mor f Y V) (k : Mor g Y V) : Mor (fun i x => f i x + g i x) Y V :=
  Y.is_out.mor V.is_out (h.tiny.add k.tiny) fun _ => System.sheared_add_le ..

theorem Mor.neg (h : Mor f Y V) : Mor (fun i x => -f i x) Y V := Y.is_out.mor V.is_out h.tiny fun _ => (System.sheared_neg ..).le

theorem Mor.comp {g : A.Hom B} {X : φ.Flag B} (k : Mor (fun i => g i) V X) (h : Mor f Y V) :
    Mor (fun i x => g i (f i x)) Y X :=
  Y.is_out.mor X.is_out ((h.tiny.add k.tiny).tame_mul (I.tame_const 2)) fun i => System.sheared_comp_le _ _ _ _ (φ.exact i) ..

protected theorem Mor.trans (h : Mor f Y V) (k : Mor (fun _ x => x) V V') : Mor f Y V' := Mor.comp (g := .id A) k h

theorem Mor.sum (h : Mor f Y V) (k : Mor f Z V') : Mor f (Y + Z) (V + V') := by
  rw [Mor, ← oplus_add_oplus, move_add, h, k]

theorem Mor.smul (h : Mor f Y V) (t : I.K) : Mor f (t • Y) (t • V) := by rw [Mor, ← smul_oplus, move_smul, h]

theorem mor_fst : Mor (Ω := Ω.prod Ω') (fun i x => f i x.1) (Y.oplus Y') V ↔ Mor f Y V := by
  simp only [(Y.is_out.oplus Y'.is_out).mor_iff V.is_out, Y.is_out.mor_iff V.is_out, System.sheared_fst _ _ _ _ (φ.exact _)]

theorem mor_snd : Mor (Ω := Ω'.prod Ω) (fun i x => f i x.2) (Y'.oplus Y) V ↔ Mor f Y V := by
  simp only [(Y'.is_out.oplus Y.is_out).mor_iff V.is_out, Y.is_out.mor_iff V.is_out, System.sheared_snd _ _ _ _ (φ.exact _)]

theorem mor_inl {X : φ.Flag B} : Mor (A := A.prod B) (fun i x => (f i x, 0)) Y (V.oplus X) ↔ Mor f Y V := by
  simp only [Y.is_out.mor_iff (A := A.prod B) (V.is_out.oplus X.is_out), Y.is_out.mor_iff V.is_out,
    System.sheared_inl _ _ _ _ (φ.exact _)]

theorem mor_inr {X : φ.Flag B} : Mor (A := B.prod A) (fun i x => (0, f i x)) Y (X.oplus V) ↔ Mor f Y V := by
  simp only [Y.is_out.mor_iff (A := B.prod A) (X.is_out.oplus V.is_out), Y.is_out.mor_iff V.is_out,
    System.sheared_inr _ _ _ _ (φ.exact _)]

theorem mor_move (e : ∀ i, Ω' i ≃ Ω i) : Mor f (Y'.move e) V ↔ Mor (fun i x => f i (e i x)) Y' V := by
  simp only [(Y'.is_out.move e).mor_iff V.is_out, Y'.is_out.mor_iff V.is_out, System.sheared_move]

theorem mor_move_right (e : ∀ i, A i ≃+ B i) :
    Mor (A := B) (fun i x => e i (f i x)) Y (V.move fun i => e i) ↔ Mor f Y V := by
  simp only [Y.is_out.mor_iff (A := B) (V.is_out.move _), Y.is_out.mor_iff V.is_out, System.sheared_move_right]

theorem Mor.prod {g : ∀ i, Ω i → B i} {X : φ.Flag B} (h : Mor f Y V) (k : Mor g Y X) :
    Mor (A := A.prod B) (fun i x => (f i x, g i x)) Y (V.oplus X) := ((mor_inl.2 h).add (mor_inr.2 k)).congr (by simp)

theorem mor_oplus {g : ∀ i, Ω' i → B i} {X : φ.Flag B} :
    Mor (Ω := Ω.prod Ω') (A := A.prod B) (fun i x => (f i x.1, g i x.2)) (Y.oplus Y') (V.oplus X) ↔ Mor f Y V ∧ Mor g Y' X := by
  rw [Mor, Mor, Mor, ← oplus_inj, ← move_oplus, ← oplus_oplus_comm, move_move]
  conv_rhs => rw [← move_inj (Ω' := (Ω.prod Ω').prod (A.prod B)) (e := fun _ => .prodProdProdComm _ _ _ _), move_move]
  rfl

structure IsState (Y : φ.Flag A) : Prop where
  refl : Mor (fun _ x => x) Y Y
  bound : ∃ b, Mor (fun _ x => x) (φ.one A (-b)) Y ∧ Mor (fun _ x => x) Y (φ.one A b)
  balanced : Y.pair (φ.one A 1) + Y.pair (φ.one A (-1)) = 0

theorem pair_one_add_le (Y : φ.Flag Ω) (b : I.K) : Y.pair (φ.one Ω b) + Y.pair (φ.one Ω (-b)) ≤ 0 := by
  simpa [pair_comm Y] using le_pair_add (φ.one Ω b) (φ.one Ω (-b)) Y

theorem isState_one (b : I.K) : (φ.one A b).IsState :=
  ⟨mor_one _ le_rfl, ⟨|b|, mor_one _ (neg_abs_le b), mor_one _ (le_abs_self b)⟩, by simp⟩

theorem isState_zero : (0 : φ.Flag A).IsState := by simpa using isState_one (φ := φ) (A := A) 0

theorem IsState.add (h : V.IsState) (k : V'.IsState) : (V + V').IsState := by
  obtain ⟨a, l, r⟩ := h.bound
  obtain ⟨b, l', r'⟩ := k.bound
  refine ⟨h.refl.sum k.refl, ⟨a + b, by simpa only [neg_add, one_add_one] using l.sum l', by simpa using r.sum r'⟩, ?_⟩
  linarith [pair_one_add_le (V + V') 1, h.balanced, k.balanced, le_pair_add V V' (φ.one A 1), le_pair_add V V' (φ.one A (-1))]

theorem IsState.smul (h : V.IsState) (t : I.K) : (t • V).IsState := by
  rcases le_total t 0 with k | k
  · rw [smul_nonpos k]; exact isState_zero
  obtain ⟨b, l, r⟩ := h.bound
  refine ⟨h.refl.smul t, ⟨t * b, by simpa [smul_one k] using l.smul t, by simpa [smul_one k] using r.smul t⟩, ?_⟩
  rw [pair_smul k, pair_smul k, ← mul_add, h.balanced, mul_zero]

theorem isState_oplus {X : φ.Flag B} : IsState (A := A.prod B) (V.oplus X) ↔ V.IsState ∧ X.IsState := by
  have m {V V' : φ.Flag A} {X X' : φ.Flag B} := mor_oplus (f := fun _ x => x) (g := fun _ x => x) (Y := V) (V := V') (Y' := X) (X := X')
  have e (b) : φ.one (A.prod B) b = (φ.one A b).oplus (φ.one B b) := one_oplus_one.symm
  constructor
  · rintro ⟨h, ⟨b, l, r⟩, k⟩
    simp only [e, pair_oplus] at k l r
    have := pair_one_add_le V 1
    have := pair_one_add_le X 1
    exact ⟨⟨(m.1 h).1, ⟨b, (m.1 l).1, (m.1 r).1⟩, by linarith⟩, (m.1 h).2, ⟨b, (m.1 l).2, (m.1 r).2⟩, by linarith⟩
  · rintro ⟨⟨h, ⟨a, l, r⟩, k⟩, h', ⟨b, l', r'⟩, k'⟩
    refine ⟨m.2 ⟨h, h'⟩, ⟨max a b, ?_⟩, ?_⟩ <;> simp only [e, pair_oplus]
    · exact ⟨m.2 ⟨(mor_one _ (by simp)).trans l, (mor_one _ (by simp)).trans l'⟩,
        m.2 ⟨r.trans (mor_one _ (by simp)), r'.trans (mor_one _ (by simp))⟩⟩
    · linarith

theorem IsState.move (h : V.IsState) (e : ∀ i, A i ≃+ B i) : IsState (A := B) (V.move fun i => e i) := by
  have m {V V' : φ.Flag A} (h : Mor (fun _ x => x) V V') : Mor (A := B) (fun _ x => x) (V.move fun i => e i) (V'.move fun i => e i) :=
    (mor_move _).2 ((mor_move_right e).2 h)
  obtain ⟨b, l, r⟩ := h.bound
  refine ⟨m h.refl, ⟨b, by simpa using m l, by simpa using m r⟩, ?_⟩
  simpa only [← move_one (Ω := A) (Ω' := B) (e := fun i => e i), pair_move] using h.balanced

@[simp] theorem quot_bot : φ.quot (A := A) (fun _ => ⊥) = φ.one A (-1) := (is_quot _).eq (is_one I.is_one.neg) (by simp)
@[simp] theorem quot_top : φ.quot (A := A) (fun _ => ⊤) = 0 := (is_quot _).eq is_zero (by simp)

theorem isState_quot (H : ∀ i, AddSubgroup (A i)) : (φ.quot H).IsState :=
  ⟨mor_quot (.id A) fun _ _ => id, ⟨1, quot_bot (φ := φ) (A := A) ▸ mor_quot (.id A) (by simp),
    Mor.trans (mor_quot (H' := fun _ => ⊤) (.id A) (by simp)) (by simpa using mor_one (φ := φ) (Ω := A) (fun _ x => x) zero_le_one)⟩,
    (((is_quot H).pair (is_one I.is_one)).add ((is_quot H).pair (is_one I.is_one.neg))).unique I.is_zero
      (by simp [System.pair_quot_whole, neg_div])⟩

theorem IsState.pair_one (h : V.IsState) (b : I.K) : V.pair (φ.one A b) = b * V.pair (φ.one A 1) := by
  rcases le_total 0 b with k | k
  · rw [← pair_smul_right k, smul_one k, mul_one]
  · rw [eq_neg_of_add_eq_zero_left h.balanced, ← neg_mul_comm, ← pair_smul_right (neg_nonneg.2 k), smul_one (neg_nonneg.2 k)]
    simp

theorem IsState.add_one_neg (h : V.IsState) (b : I.K) : V + φ.one A b + φ.one A (-b) = V :=
  add_add_cancel (by simp) (by simp [h.pair_one b, h.pair_one (-b)])

theorem IsState.pair_add_one (h : V.IsState) (k : V'.IsState) (b : I.K) :
    (V + φ.one A b).pair V' = V.pair V' + b * V'.pair (φ.one A 1) := by
  have l := le_pair_add V (φ.one A b) V'
  have r := le_pair_add (V + φ.one A b) (φ.one A (-b)) V'
  rw [pair_comm (φ.one A _), k.pair_one] at l r
  rw [h.add_one_neg] at r
  linarith

theorem IsState.add_one_add (h : V.IsState) (k : V'.IsState) (b : I.K) : V + φ.one A b + V' = V + V' + φ.one A b := by
  have s := h.add k
  have t := s.add (isState_one b)
  have d : (V + V').pair (φ.one A 1) = V.pair (φ.one A 1) + V'.pair (φ.one A 1) := by
    linarith [s.balanced, h.balanced, k.balanced, le_pair_add V V' (φ.one A 1), le_pair_add V V' (φ.one A (-1))]
  have e := pair_add_self V' V
  rw [add_comm V'] at e
  refine eq_of_pair ?_
  grw [← le_pair_add (V + φ.one A b) V' (V + V' + _), ← le_pair_add V (φ.one A b) (V + V' + _)]
  rw [pair_comm V (_ + _), pair_comm V' (_ + _), pair_comm (φ.one A b) (_ + _), s.pair_add_one h, s.pair_add_one k,
    s.pair_add_one (isState_one b)]
  simp only [pair_add_add, pair_add_self, h.pair_add_one k, s.pair_one b, h.pair_one b, d, e, Flag.pair_one, pair_comm V' V]
  linarith

theorem IsState.add_one_add_one (h : V.IsState) (a b : I.K) : V + φ.one A a + φ.one A b = V + φ.one A (a + b) := by
  rw [add_comm V, ← (isState_one a).add_one_add h, one_add_one, add_comm]

theorem Mor.antisymm (h : Mor (fun _ x => x) V V') (k : Mor (fun _ x => x) V' V) : V = V' := by
  have : (V.oplus V').move (Ω' := A.toSpace.prod A) (fun i => (Equiv.refl _).prodCongr (.neg (A i))) = V'.oplus V := by
    conv_rhs => rw [← oplus_comm, ← h, ← oplus_comm (Y := V'), ← k.neg, ← oplus_comm (Y := V), ← h]
    simp only [move_move]
    exact move_congr (by simp)
  rw [move_oplus (fun _ => .refl _), move_refl, oplus_inj] at this
  exact this.1

end Flag
end Fibre
end FiniteCoverTheory.DivisibilityMarkings
