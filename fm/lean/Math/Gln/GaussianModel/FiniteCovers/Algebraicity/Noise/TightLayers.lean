import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Degree
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Layer
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

def FiniteCoverTheory.Shtuka₂.System.excess (S : System) {A : Type} [AddCommGroup A] (u : ℝ) (y : S.Flag A) : ℝ :=
  GaussianFoundations.Flag.pair y (S.whole A (-1)) -
    GaussianFoundations.Flag.pair (S.oplus y (S.whole A (-u))) (S.quot ((AddMonoidHom.id A).coprod (.id A)).ker + S.whole (A × A) (-1))

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Heights
variable {I : Index} {G : Type} {W : Ground G} {A B : FinAb I}

namespace Heights
variable {φ : Fibre I} {Y N : φ.State A} {y : φ.Seq A} {u : I.K}

theorem is_one' (φ : Fibre I) (A : FinAb I) : (1 : φ.State A).RepresentsState fun i => (φ.S i).whole (A i) (-1) := is_one I.is_one
theorem is_neg_one (φ : Fibre I) (Ω : Space I) : (φ.one Ω (-1)).RepresentsFlag fun i => (φ.S i).whole (Ω i) 1 := by
  simpa using is_one (φ := φ) (Ω := Ω) I.is_one.neg

theorem pair_one (Y : φ.State A) (b : I.K) : Y.flag.pair (φ.one A b) = b * Y.dim := by
  have := (Flag.isState_one (φ := φ) (A := A) 0).pair_add_one Y.isState b
  rw [Flag.pair_comm]
  simpa [State.dim, State.pair] using this

theorem dim_inf (Y Z : φ.State A) :
    (Y ⊓ Z).dim = (Y.prod Z).pair (φ.subgroup fun i => ((FinAb.Hom.id A).coprod (.id A) i).ker) := by
  have := (Y.prod Z).dim_map_add_ker ((FinAb.Hom.id A).coprod (.id A))
  rw [State.dim_ker, State.map_coprod, State.map_id, State.map_id, State.dim_prod] at this
  linarith [Y.dim_sup_add_inf Z]

theorem dim_above (Y : φ.State A) (u : I.K) : (Y.above u).dim = Y.dim - (Y ⊓ u • 1).dim := eq_sub_of_add_eq' (Y.pair_cut 1 u)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Fibre.State.is_excess {v} (h : Y.RepresentsState y) (k : I.IsTameRepresentative v u) (p : 0 ≤ u) :
    I.IsTameRepresentative (fun i => (φ.S i).excess (v i) (y i) / I.U i) (Y.above u).dim := by
  simp only [System.excess, sub_div, dim_above, dim_inf]
  exact (h.pair (is_one' φ A)).sub ((h.oplus (State.flag_smul_one (φ := φ) p ▸ is_one k)).pair (State.is_subgroup _))

def selfPairingDefectNoise (S : System) {A : Type} [AddCommGroup A] (y : S.Flag A) : ℝ :=
  GaussianFoundations.Flag.mean y ^ 2 + S.sheared (fun x => x) y y ^ 2 + S.sheared (fun x => x) 0 y ^ 2 + S.sheared (fun x => x) y (S.whole A (-1)) ^ 2 +
    |GaussianFoundations.Flag.pair y (S.whole A (-1)) + GaussianFoundations.Flag.pair y (S.whole A 1)| + |GaussianFoundations.Flag.pair y (S.whole A (-1)) - ‖y‖ ^ 2|

theorem is_selfPairingDefectNoise (h : Y.RepresentsState y) (le : Y ≤ 1) : I.IsTameRepresentative (fun i => selfPairingDefectNoise (φ.S i) (y i) / I.U i) |Y.dim - Y.pair Y| := by
  have t := Index.is_zero_iff.2 <| ((h.tame.len.add ((h.mor_iff h).1 Y.isState.refl)).add ((Flag.is_zero.mor_iff h).1 Y.nonneg)).add
    ((h.mor_iff (is_one' φ A)).1 (State.le_iff_mor.1 le))
  have b := ((h.pair (is_one I.is_one)).add (h.pair (is_neg_one φ A))).abs
  rw [Y.isState.balanced, abs_zero] at b
  have := (t.add b).add ((h.pair (is_one' φ A)).sub h.size).abs
  rw [add_zero, zero_add] at this
  exact this.congr (.of_forall fun i => by simp only [← add_div, ← sub_div, abs_div, abs_of_pos (I.U_pos i), selfPairingDefectNoise])

theorem exists_isSelfPairedStateNoise (h : I.Tiny fun i => selfPairingDefectNoise (φ.S i) (y i) / I.U i) : ∃ N : φ.State A, N.IsSelfPairedStateNoise ∧ N.RepresentsState y := by
  have part {f g : I → ℝ} (h : I.Tiny fun i => (f i + g i) / I.U i) (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ g i) :
      (I.Tiny fun i => f i / I.U i) ∧ I.Tiny fun i => g i / I.U i := by
    constructor <;> refine h.of_le (.of_forall fun i => ?_) <;> have := I.U_pos i <;> have := p i <;> have := q i <;>
      rw [abs_of_nonneg (by positivity)] <;> gcongr <;> linarith
  have abs {f : I → ℝ} (h : I.Tiny fun i => |f i| / I.U i) : I.IsTameRepresentative (fun i => f i / I.U i) 0 :=
    Index.is_zero_iff.2 (h.mono (by simp [abs_div]))
  obtain ⟨h, h6⟩ := part h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, h5⟩ := part h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, h4⟩ := part h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h, h3⟩ := part h (fun _ => by positivity) fun _ => by positivity
  obtain ⟨h1, h2⟩ := part h (fun _ => by positivity) fun _ => by positivity
  have t : φ.Tame y := by
    refine ⟨((is_one' φ A).tame.size.add (h6.add h6).tame).of_le (.of_forall fun i => ?_), h1⟩
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity), ← add_div, ← add_div]
    gcongr
    linarith [(sq_nonneg _).trans_eq (dist_sq_eq (y i) ((φ.S i).whole (A i) (-1))),
      neg_abs_le (GaussianFoundations.Flag.pair (y i) ((φ.S i).whole (A i) (-1)) - ‖y i‖ ^ 2)]
  have s := t.is
  have nn := (Flag.is_zero.mor_iff s).2 h3
  have le := (s.mor_iff (is_one I.is_one)).2 h4
  refine ⟨⟨_, ⟨(s.mor_iff s).2 h2, ⟨1, ?_, le⟩, ?_⟩, nn⟩, ⟨State.le_iff_mor.2 le, (sub_eq_zero.1 ?_).symm⟩, s⟩
  · exact Flag.Mor.comp (g := .id A) nn (Flag.one_zero (φ := φ) ▸ Flag.mor_one (fun _ x => x) (by norm_num))
  · exact ((s.pair (is_one I.is_one)).add (s.pair (is_neg_one φ A))).unique (abs h5) (.of_forall fun _ => (add_div ..).symm)
  · exact ((s.pair (is_one I.is_one)).sub s.size).unique (abs h6) (.of_forall fun _ => (sub_div ..).symm)

theorem exists_approx_layer_above (Y : φ.State A) (p : 0 ≤ u) {ε : I.K} (pos : 0 < ε) : ∃ t δ : I.K, 0 ≤ t ∧ 0 < δ ∧
    let S := δ⁻¹ • (Y.above t ⊓ δ • 1); S ≤ 1 ∧ S.dim - S.pair S ≤ ε ∧ u * S.dim + (Y.above u).dim - Y.pair S ≤ ε * (u + A.size) := by
  have a0 : 0 ≤ A.size := State.dim_one (φ := φ) ▸ State.dim_nonneg _
  obtain ⟨n, hn⟩ : ∃ n : I.N, A.size / ε < n.val := ⟨(A.size / ε).floor + 1, mod_cast Index.K.lt_floor_add_one _⟩
  have n0 : 0 < n.val := lt_of_le_of_lt (by positivity) hn
  obtain ⟨δ, δ0, e⟩ : ∃ δ > 0, n.val * δ = ε := ⟨ε / n.val, by positivity, by field_simp⟩
  let S (j : I.N) := δ⁻¹ • (Y.above (u + j.val * δ) ⊓ δ • 1)
  have cancel (N : φ.State A) : δ⁻¹ • δ • N = N := by rw [State.smul_smul (by positivity), inv_mul_cancel₀ δ0.ne', State.one_smul]
  have le (j) : S j ≤ 1 := (State.smul_le_smul le_rfl inf_le_right).trans (cancel 1).le
  obtain ⟨j, lt, k⟩ := n.exists_small_fall (fun j => (S j).dim) (by simpa using n0)
  replace k : (S j).dim - (S (j + 1)).dim ≤ ε := by
    have := State.dim_mono (le 0)
    rw [State.dim_one] at this
    exact le_of_mul_le_mul_left (by linarith [(div_lt_iff₀ pos).1 hn, (S n).dim_nonneg]) n0
  have j0 := mul_nonneg j.val_nonneg δ0.le
  obtain ⟨N, l⟩ := Y.exists_layer (u := u + j.val * δ + δ) (by positivity)
  have up : N ≤ S j := (cancel N).ge.trans (State.smul_le_smul le_rfl (l.smul_le_above_inf_of_isLayer (by positivity)))
  have low : (S (j + 1)).dim ≤ N.dim := State.dim_mono <|
    (State.smul_le_smul le_rfl (by simpa only [Index.N.val_add, Index.N.val_one, add_one_mul, add_assoc] using l.above_inf_smul_one_le)).trans (cancel N).le
  refine ⟨u + j.val * δ, δ, by positivity, δ0, le j, ?_, ?_⟩
  · linarith [State.pair_mono up up, l.isSelfPairedNoise.pair_self]
  · have a := dim_above (Y.above u) (j.val * δ + δ)
    have b := State.dim_mono (inf_le_right (a := Y.above u) (b := (j.val * δ + δ) • 1))
    rw [State.above_above p (by positivity), ← add_assoc] at a
    rw [State.dim_smul (by positivity), State.dim_one] at b
    have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Index.N.val_add_one_le lt) δ0.le) a0
    rw [e] at c
    linarith [State.pair_mono (le_refl Y) up, ((State.isLayer_iff l.pos).1 l).2, mul_nonneg (add_nonneg j0 δ0.le) N.dim_nonneg,
      mul_le_mul_of_nonneg_left (add_le_add k low) p]

end Heights

structure Marks (W : Ground G) (A : FinAb I) where
  flag : ∀ i, ℕ × G → W.Flag (A i)
  weight : Weights W I
  isMarking (i) : IsMarking W.Split (flag i)
  neutral : ∀ᶠ i in I.𝒰, ∀ v, Neutral (flag i v)
  state (v : I → ℕ × G) : ∃ (Y : (W.generic I).State A) (y : ∀ i, W.Flag (A i)), Y ≤ 1 ∧ Y.RepresentsState y ∧
    ∀ᶠ i in I.𝒰, flag i (v i) = ((weight.val i (v i) : ℝ) • y i)

variable [Group G] [Finite G] {ξ ξ' : I → ℝ} {H H' a b u u' : I.K} {Y Y' N N' m : (W.generic I).State A}
  {Z : (W.generic I).State B} {y c : ∀ i, W.Flag (A i)}

namespace Ground
variable (W) {A : Type} [AddCommGroup A] [Finite A] (U _b u ξ : ℝ) (C : ℕ × G → W.Flag A)

def pieceErr (y : W.Flag A) : ℝ := selfPairingDefectNoise W.toSystem y / U + max 0 ((height y).toReal / (Real.exp ξ * U) -
  loc (fun v => ((Real.exp ξ : ℝ) • C v)) y / (Real.exp ξ * U) + u * (GaussianFoundations.Flag.pair y (W.whole A (-1)) / U) +
    W.excess u (translateAverage C (Real.exp ξ) 1) / U)

theorem exists_best : ∃ y : W.Flag A, 0 < U → height y ≠ ⊤ ∧ ∀ z, height z ≠ ⊤ → W.pieceErr U u ξ C y ≤ W.pieceErr U u ξ C z + 1 / U := by
  by_cases p : 0 < U
  · have : Nonempty {y : W.Flag A // height y ≠ ⊤} := ⟨0, by simp⟩
    obtain ⟨y, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ y : {y : W.Flag A // height y ≠ ⊤}, W.pieceErr U u ξ C y) (one_div_pos.2 p))
    refine ⟨y, fun _ => ⟨y.2, fun z k => h.le.trans (add_le_add (ciInf_le_of_le ⟨0, ?_⟩ ⟨z, k⟩ le_rfl) le_rfl)⟩⟩
    rintro _ ⟨x, rfl⟩
    unfold pieceErr selfPairingDefectNoise
    positivity
  · exact ⟨0, (absurd · p)⟩

end Ground

@[irreducible] def Ground.piece (W : Ground G) {A : Type} [AddCommGroup A] [Finite A] (U _b u ξ : ℝ) (C : ℕ × G → W.Flag A) :
    W.Flag A := (W.exists_best U u ξ C).choose

namespace Weights
variable (Δ : Weights W I)

protected def loc (ξ : I → ℝ) (Y m : (W.generic I).State A) : I.K := Δ.term ξ Y.flag m.flag

theorem is_loc (h : Y.RepresentsState y) (k : m.RepresentsState c) : I.IsTameRepresentative (fun i =>
    loc (fun v => ((Real.exp (ξ i) * Δ.val i v : ℝ) • c i)) (y i) / (Real.exp (ξ i) * I.U i)) (Δ.loc ξ Y m) := by
  simpa only [Weights.loc, Δ.term_eq k, GaussianFoundations.Flag.smul_smul _ (Real.exp_nonneg _) (Δ.nonneg _ _)] using Flag.RepresentsFlag.loc h (Δ.isTame k) ξ

@[simps] def marks (h : m.RepresentsState c) (le : m ≤ 1) (k : ∀ᶠ i in I.𝒰, Neutral (c i)) : Marks W A where
  flag i v := ((Δ.val i v : ℝ) • c i)
  weight := Δ
  isMarking := (Δ.isTame h).1
  neutral := k.mono fun i k v => neutral_dil (Δ.nonneg i v) k
  state _ := ⟨m, c, le, h, .of_forall fun _ => rfl⟩

def twist (A : FinAb I) : Marks W A := Δ.marks (is_one' _ A) le_rfl (.of_forall fun _ => W.neutral_whole _)

instance instAdd : Add (Weights W I) := ⟨fun Δ Δ' => ⟨fun i v => Δ.val i v + Δ'.val i v, fun i v => add_nonneg (Δ.nonneg i v) (Δ'.nonneg i v),
  fun i => (Δ.isMarking i).map₂ (Δ'.isMarking i) (· + ·),
  by simpa only [mass_add (Δ.isMarking _).toSupp (Δ'.isMarking _).toSupp] using Δ.tame.add Δ'.tame⟩⟩

protected def turn (σ : G) : Weights W I :=
  ⟨fun i v => Δ.val i (v.1, v.2 * σ⁻¹), fun _ _ => Δ.nonneg _ _, fun i => (Δ.isMarking i).colour (· * σ⁻¹),
    by simpa only [mass_colour] using Δ.tame⟩

def scale {t : I → ℝ} (h : I.IsTameRepresentative t a) (p : ∀ i, 0 ≤ t i) : Weights W I :=
  ⟨fun i v => t i * Δ.val i v, fun i v => mul_nonneg (p i) (Δ.nonneg i v), fun i => (Δ.isMarking i).map (t i * ·),
    by simpa only [mass_const_mul] using h.tame.mul Δ.tame⟩

@[simp] theorem val_add (Δ' : Weights W I) (i v) : (Δ + Δ').val i v = Δ.val i v + Δ'.val i v := rfl

@[simp] theorem total_add (Δ' : Weights W I) : (Δ + Δ').total = Δ.total + Δ'.total :=
  (is_total _).unique (Δ.is_total.add Δ'.is_total) (.of_forall fun i => mass_add (Δ.isMarking i).toSupp (Δ'.isMarking i).toSupp)

@[simp] theorem total_turn (σ : G) : (Δ.turn σ).total = Δ.total := (is_total _).unique Δ.is_total (.of_forall fun _ => mass_colour _ _)

@[simp] theorem total_scale {t : I → ℝ} (h : I.IsTameRepresentative t a) (p) : (Δ.scale h p).total = a * Δ.total :=
  (is_total _).unique (h.mul Δ.is_total) (.of_forall fun _ => mass_const_mul _ _)

theorem total_nonneg : 0 ≤ Δ.total := I.is_zero.le Δ.is_total (.of_forall fun i => mass_nonneg (Δ.nonneg i))

theorem loc_one : Δ.loc ξ Y 1 = Δ.total * Y.dim := by
  have a := Δ.le_term_add (ξ := ξ) (Y := Y.flag) Flag.neutral_zero (Flag.neutral_one 1)
  have b := Δ.le_term_add (ξ := ξ) (Y := Y.flag) (Flag.neutral_one 1) (Flag.neutral_one (-1))
  simp [Heights.pair_one] at a b
  exact le_antisymm b a

theorem loc_le (h : m.Neutral) (le : m ≤ 1) : Δ.loc ξ Y m ≤ Δ.total * Y.dim := by
  obtain ⟨b, e⟩ := State.exists_graph_parts 1 (.id A) m
  have n (b) := (Flag.neutral_one (W := W) (Ω := A.toSpace) b).oplus (Flag.neutral_zero (Ω := A.toSpace))
  have v := ((State.neutral_one (W := W) (A := A)).flag.oplus h.flag).move (Ω' := A.toSpace.prod A) fun i => gate (FinAb.Hom.id A i)
  have p := Δ.le_term_add (ξ := ξ) (Y := Flag.oplus 0 Y.flag) v (n b)
  have q := Δ.le_term_add (ξ := ξ) (Y := Flag.oplus 0 Y.flag) (v.add (n b)) (n (-b))
  have r := Δ.term_move (ξ := ξ) (Y := Flag.oplus 0 Y.flag) (m := (1 : (W.generic I).State A).flag.oplus m.flag)
    (Ω' := A.toSpace.prod A) fun i => gate (FinAb.Hom.id A i)
  rw [show (Flag.oplus 0 Y.flag).move (Ω' := A.toSpace.prod A) (fun i => gate (FinAb.Hom.id A i)) = _ from Y.nonneg] at r
  rw [e, State.map_id, sup_eq_left.2 le] at q
  simp only [term_oplus, zero_term, Flag.pair_oplus, Flag.pair_zero, Flag.zero_pair] at p q r
  rw [← Δ.loc_one (ξ := ξ), Weights.loc, Weights.loc]
  linarith

end Weights

namespace Marks
variable (C D : Marks W A) (C' : Marks W B)

theorem isTame : IsTame A.toSpace C.flag := ⟨C.isMarking, C.weight.tame_mass_sq fun v =>
  let ⟨_, _, _, s, e⟩ := C.state v; ⟨_, s.tame.size, e.mono fun _ e => e ▸ GaussianFoundations.Flag.norm_smul _ (C.weight.nonneg _ _)⟩⟩

theorem state_of_le (v : I → ℕ × G) {Δ : I → ℝ} (le : ∀ i, C.weight.val i (v i) ≤ Δ i) :
    ∃ (a : I.K) (Y : (W.generic I).State A) (y : ∀ i, W.Flag (A i)), I.IsTameRepresentative (fun i => C.weight.val i (v i) / Δ i) a ∧ 0 ≤ a ∧
      Y ≤ a • 1 ∧ Y ≤ 1 ∧ Y.RepresentsState y ∧ ∀ᶠ i in I.𝒰, C.flag i (v i) = ((Δ i : ℝ) • y i) := by
  obtain ⟨Y, y, l, s, e⟩ := C.state v
  have p (i) := C.weight.nonneg i (v i)
  have q (i) := (p i).trans (le i)
  have one (i) := div_le_one_of_le₀ (le i) (q i)
  have r := ((I.tame_const 1).of_le (.of_forall fun i => (abs_of_nonneg (div_nonneg (p i) (q i))).trans_le (one i))).is
  refine ⟨_, _ • Y, _, r, I.is_zero.le r (.of_forall fun i => div_nonneg (p i) (q i)), State.smul_le_smul le_rfl l,
    (State.smul_le_smul (r.le I.is_one (.of_forall one)) l).trans_eq State.one_smul, s.smul r, e.mono fun i e => ?_⟩
  rw [e, GaussianFoundations.Flag.smul_smul _ (q i) (div_nonneg (p i) (q i)), mul_div_cancel_of_imp' fun z => le_antisymm (z ▸ le i) (p i)]

@[simps] protected def turn (σ : G) : Marks W A :=
  ⟨fun i v => C.flag i (v.1, v.2 * σ⁻¹), C.weight.turn σ, fun i => (C.isMarking i).colour (· * σ⁻¹), C.neutral.mono fun _ h _ => h _,
    fun v => C.state fun i => ((v i).1, (v i).2 * σ⁻¹)⟩

@[simps] def prod : Marks W (A.prod B) where
  flag i v := W.oplus (C.flag i v) (C'.flag i v)
  weight := C.weight + C'.weight
  isMarking := (C.isTame.oplus C'.isTame).1
  neutral := (C.neutral.and C'.neutral).mono fun _ h v => W.neutral_oplus (h.1 v) (h.2 v)
  state v := by
    obtain ⟨-, Y, y, -, -, -, l, s, e⟩ := C.state_of_le v fun i => le_add_of_nonneg_right (C'.weight.nonneg i (v i))
    obtain ⟨-, Z, z, -, -, -, l', s', e'⟩ := C'.state_of_le v fun i => le_add_of_nonneg_left (C.weight.nonneg i (v i))
    exact ⟨Y.prod Z, _, (State.prod_mono l l').trans_eq State.one_prod_one, s.oplus s',
      (e.and e').mono fun i e => by rw [e.1, e.2, ← W.dil_oplus]; rfl⟩

@[simps] def add : Marks W A where
  flag i v := (C.flag i v + D.flag i v)
  weight := C.weight + D.weight
  isMarking := (C.isTame.isTame_add D.isTame).1
  neutral := (C.neutral.and D.neutral).mono fun _ h v => neutral_flag_add (h.1 v) (h.2 v)
  state v := by
    obtain ⟨a, Y, y, r, p, l, -, s, e⟩ := C.state_of_le v fun i => le_add_of_nonneg_right (D.weight.nonneg i (v i))
    obtain ⟨b, Z, z, r', p', l', -, s', e'⟩ := D.state_of_le v fun i => le_add_of_nonneg_left (C.weight.nonneg i (v i))
    refine ⟨Y + Z, _, (State.add_le_add l l').trans ?_, s.add s', (e.and e').mono fun i e => by rw [e.1, e.2, ← flag_smul_add]; rfl⟩
    rw [← State.add_smul p p']
    exact (State.smul_le_smul ((r.add r').le I.is_one (.of_forall fun _ => (add_div ..).ge.trans (div_self_le_one _))) le_rfl).trans_eq
      State.one_smul

theorem maps_zero : Heights.Maps (.id A) (fun i v => ((C.weight.val i v : ℝ) • 0 : GaussianFoundations.Flag _)) C.flag := C.weight.maps fun v =>
  let ⟨Y, _, _, s, e⟩ := C.state v; ⟨⊥, Y, _, _, Flag.is_zero, s, by simp, e.mono fun _ e => ⟨rfl, e⟩⟩

theorem maps_self : Heights.Maps (.id A) C.flag C.flag := C.weight.maps fun v =>
  let ⟨Y, _, _, s, e⟩ := C.state v; ⟨Y, Y, _, _, s, s, by simp, e.mono fun _ e => ⟨e, e⟩⟩

theorem maps_twist : Heights.Maps (.id A) C.flag (C.weight.twist A).flag := C.weight.maps fun v =>
  let ⟨Y, _, l, s, e⟩ := C.state v; ⟨Y, 1, _, _, s, is_one' _ A, by simpa, e.mono fun _ e => ⟨e, rfl⟩⟩

private theorem balanced : I.IsTameRepresentative (fun i => (mass fun v => GaussianFoundations.Flag.pair (C.flag i v) (W.whole (A i) (-1))) / I.U i +
    (mass fun v => GaussianFoundations.Flag.pair (C.flag i v) (W.whole (A i) 1)) / I.U i) 0 := by
  have := C.weight.tiny_mass (e := fun i v => (GaussianFoundations.Flag.pair (C.flag i v) (W.whole (A i) (-1)) + GaussianFoundations.Flag.pair (C.flag i v) (W.whole (A i) 1)) * (I.U i)⁻¹)
    fun v => by
      obtain ⟨Y, y, -, s, e⟩ := C.state v
      refine ⟨_, Index.is_zero_iff.1 (Y.isState.balanced ▸ (s.pair (is_one I.is_one)).add (s.pair (is_neg_one _ _))), e.mono fun i e => ?_⟩
      simp only [e, GaussianFoundations.Flag.pair_smul_left _ _ (C.weight.nonneg _ _)]
      ring
  refine (Index.is_zero_iff.2 this).congr (.of_forall fun i => ?_)
  rw [mass_mul_const, mass_add ((C.isMarking i).map (GaussianFoundations.Flag.pair · _)).toSupp ((C.isMarking i).map (GaussianFoundations.Flag.pair · _)).toSupp]
  ring

theorem exists_is_translateAverage (ξ : I → ℝ) : ∃ Y : (W.generic I).State A, Y.RepresentsState fun i => translateAverage (C.flag i) (Real.exp (ξ i)) 1 := by
  have t : (W.generic I).Tame (Ω := A.toSpace) fun i => translateAverage (C.flag i) (Real.exp (ξ i)) 1 := by
    refine ⟨C.isTame.2.of_le (.of_forall fun i => ?_), ?_⟩
    · have := I.U_pos i
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (norm_translateAverage_le_mass (C.isMarking i) (Real.exp_pos _) 1) 2) this.le
    · simp only [len_translateAverage (C.isMarking _) (Real.exp_pos _)]
      exact C.weight.tiny_mass_sq fun v => let ⟨_, _, _, s, e⟩ := C.state v
        ⟨_, s.tame.len, e.mono fun _ e => e ▸ GaussianFoundations.Flag.mean_smul _ (C.weight.nonneg _ _)⟩
  have s := t.is
  have nn := C.maps_zero.mor (C.weight.isTame Flag.is_zero) C.isTame (Y := 0) (by simpa using Flag.is_zero) s
  have up := C.maps_twist.mor C.isTame (isTame _) s (C.weight.total_smul_is_translateAverage (is_one I.is_one) (.of_forall fun _ => W.neutral_whole _) ξ)
  rw [Flag.smul_one C.weight.total_nonneg, mul_one] at up
  refine ⟨⟨_, ⟨C.maps_self.mor C.isTame C.isTame s s, ⟨_, ?_, up⟩, le_antisymm ?_ ?_⟩, nn⟩, s⟩
  · exact nn.comp (Flag.one_zero (φ := W.generic I) ▸ Flag.mor_one (fun _ x => x) (neg_nonpos.2 C.weight.total_nonneg))
  · rw [Flag.pair_comm, Flag.pair_comm (cls ..)]
    exact (Flag.le_pair_add ..).trans (by simp)
  · refine C.balanced.le ((s.pair (is_one I.is_one)).add (s.pair (is_neg_one _ _))) (.of_forall fun i => ?_)
    have := I.U_pos i
    gcongr <;> exact mass_pair_le_pair_translateAverage (C.isMarking i) (W.neutral_whole _) (Real.exp_pos _) 1

protected def av (ξ : I → ℝ) : (W.generic I).State A := (C.exists_is_translateAverage ξ).choose

protected def loc (ξ : I → ℝ) (Y : (W.generic I).State A) : I.K := Y.flag.loc ξ C.flag

theorem av_is_translateAverage (ξ : I → ℝ) : (C.av ξ).RepresentsState fun i => translateAverage (C.flag i) (Real.exp (ξ i)) 1 := (C.exists_is_translateAverage ξ).choose_spec

theorem av_turn_is_translateAverage (ξ : I → ℝ) (σ : G) : ((C.turn σ).av ξ).RepresentsState fun i => translateAverage (C.flag i) (Real.exp (ξ i)) σ :=
  ((C.turn σ).av_is_translateAverage ξ).congr (.of_forall fun i => by unfold translateAverage Av.turn; simp)

theorem is_loc (ξ : I → ℝ) (h : Y.RepresentsState y) :
    I.IsTameRepresentative (fun i => loc (fun v => ((Real.exp (ξ i) : ℝ) • C.flag i v)) (y i) / (Real.exp (ξ i) * I.U i)) (C.loc ξ Y) :=
  Flag.RepresentsFlag.loc h C.isTame ξ

theorem average_prod₂ : (C.prod C').av ξ = (C.av ξ).prod (C'.av ξ) := State.ext <| ((C.prod C').av_is_translateAverage ξ).unique <|
  ((C.av_is_translateAverage ξ).oplus (C'.av_is_translateAverage ξ)).congr (.of_forall fun i => (W.translateAverage_oplus (C.isMarking i) (C'.isMarking i) _ _).symm)

theorem loc_prod : (C.prod C').loc ξ (Y.prod Z) = C.loc ξ Y + C'.loc ξ Z := Flag.loc_oplus C.isTame C'.isTame

theorem average_marks_eq_total_smul (Δ : Weights W I) (h : m.RepresentsState c) (le k) : (Δ.marks h le k).av ξ = Δ.total • m :=
  State.ext ((av_is_translateAverage _ ξ).unique (Δ.total_smul_is_translateAverage h k ξ))

def Maps (f : A.Hom B) : Prop := I.Tiny fun i => (mass fun v => W.sheared (f i) (C.flag i v) (C'.flag i v)) ^ 2 / I.U i

variable {C C'} in
theorem maps_of_forall {f : A.Hom B} (Δ : Weights W I) (h : ∀ v : I → ℕ × G,
    ∃ (Y : (W.generic I).State A) (Z : (W.generic I).State B) (y : ∀ i, W.Flag (A i)) (z : ∀ i, W.Flag (B i)),
    Y.RepresentsState y ∧ Z.RepresentsState z ∧ Y.map f ≤ Z ∧
    ∀ᶠ i in I.𝒰, C.flag i (v i) = ((Δ.val i (v i) : ℝ) • y i) ∧ C'.flag i (v i) = ((Δ.val i (v i) : ℝ) • z i)) : C.Maps C' f := Δ.maps h

variable {C C'} in
theorem Maps.map_av_le_av {f : A.Hom B} (h : C.Maps C' f) : (C.av ξ).map f ≤ C'.av ξ :=
  State.mor_iff.1 (Heights.Maps.mor h C.isTame C'.isTame (C.av_is_translateAverage ξ) (C'.av_is_translateAverage ξ))

theorem av_le_total_smul_one : C.av ξ ≤ C.weight.total • 1 :=
  State.map_id.ge.trans ((Maps.map_av_le_av (C := C) (C' := C.weight.twist A) C.maps_twist).trans_eq (average_marks_eq_total_smul ..))

theorem deg_le_pair (h : Y.StateTrueHeightLE ξ H) : C.loc ξ Y - H ≤ (C.av ξ).pair Y := Flag.FlagTrueHeightLE.deg_le h C.isTame (C.av_is_translateAverage ξ)

theorem one_loc (b : I.K) : ((W.generic I).one A b).loc ξ C.flag = b * (C.av ξ).dim := by
  have up (b) := (Flag.neutral_one (W := W) (Ω := A.toSpace) b).ht.deg_le C.isTame (C.av_is_translateAverage ξ)
  simp only [Heights.pair_one] at up
  have key (i) (y : W.Flag (A i)) : (mass fun v => GaussianFoundations.Flag.pair (C.flag i v) y) / I.U i ≤
      loc (fun v => ((Real.exp (ξ i) : ℝ) • C.flag i v)) y / (Real.exp (ξ i) * I.U i) := by
    rw [← mul_div_mul_left _ (I.U i) (Real.exp_ne_zero (ξ i))]
    refine div_le_div_of_nonneg_right ?_ (unit_pos ξ i).le
    simpa only [GaussianFoundations.Flag.pair_smul_left _ _ (Real.exp_nonneg _), GaussianFoundations.Flag.pair_comm y, mass_const_mul] using
      pair_le_loc ((C.isMarking i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Real.exp (ξ i)))) y
  have low := C.balanced.le ((Flag.RepresentsFlag.loc (is_one I.is_one) C.isTame ξ).add (Flag.RepresentsFlag.loc (is_neg_one _ _) C.isTame ξ))
    (.of_forall fun i => add_le_add (key i _) (key i _))
  rcases le_total 0 b with p | p
  · rw [← mul_one b, ← Flag.smul_one p, Flag.loc_smul C.isTame p, mul_assoc]
    exact congrArg _ (by linarith [up 1, up (-1)])
  · rw [← neg_neg b, ← mul_neg_one, ← Flag.smul_one (neg_nonneg.2 p), Flag.loc_smul C.isTame (neg_nonneg.2 p), mul_assoc]
    exact congrArg _ (by linarith [up 1, up (-1)])

variable {C C'} in
theorem Maps.split {f : A.Hom B} (m : C.Maps C' f) (h : Y.StateTrueHeightLE ξ H) (k : Z.StateTrueHeightLE ξ H') :
    ∃ H₁ H₂, (Y.pull f Z).StateTrueHeightLE ξ H₁ ∧ (Y.map f ⊔ Z).StateTrueHeightLE ξ H₂ ∧
      C.loc ξ Y + C'.loc ξ Z + H₁ + H₂ ≤ C.loc ξ (Y.pull f Z) + C'.loc ξ (Y.map f ⊔ Z) + H + H' := by
  obtain ⟨b, e⟩ := Y.exists_graph_parts f Z
  obtain ⟨H₁, H₂, p, q, le⟩ := ((Flag.FlagTrueHeightLE.oplus h k).move _).parts C.isTame C'.isTame (by simp [C.one_loc]) e
  have t := C.isTame.oplus C'.isTame
  rw [← Flag.loc_congr (t.move (Ω' := A.toSpace.prod B) fun i => gate (f i)) t m, Flag.loc_move t, Flag.loc_oplus C.isTame C'.isTame] at le
  exact ⟨H₁, H₂, p, q, le.trans (add_assoc ..).ge⟩

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Weights.liouville (Δ : Weights W I) (h : Y.StateTrueHeightLE ξ H) (f : A.Hom B) (k : Z.StateTrueHeightLE ξ H') :
    ∃ H₁ H₂, (Y.pull f Z).StateTrueHeightLE ξ H₁ ∧ (Y.map f ⊔ Z).StateTrueHeightLE ξ H₂ ∧
    Δ.loc ξ (Y.prod Z) (State.pull 1 (f.coprod (.id B)) ⊥) + H₁ + H₂ ≤ Δ.total * (Y.pull f Z).dim + H + H' := by
  obtain ⟨b, e⟩ := Y.exists_graph_parts f Z
  obtain ⟨H₁, H₂, p, q, le⟩ := ((Flag.FlagTrueHeightLE.oplus h k).move _).parts (Δ.twist A).isTame (Δ.isTame Flag.is_zero) (by simp [one_loc]) e
  have ker : (State.pull (1 : (W.generic I).State _) (f.coprod (.id B)) ⊥).map ((FinAb.Hom.fst A B).prod (f.coprod (.id B))) =
      State.prod 1 ⊥ := by
    rw [← State.one_prod_one]
    refine le_antisymm (State.map_le_iff.2 (by simp +contextual [State.mem_prod, -State.one_prod_one])) fun x hx => ?_
    obtain ⟨x, z, rfl⟩ := FinElements.exists_pair x
    obtain ⟨one, rfl⟩ : x ∈ (1 : (W.generic I).State A) ∧ z = 0 := by simpa [State.mem_prod] using hx
    exact State.mem_map.2 ⟨FinElements.pair x (-f.app x),
      by simpa [State.mem_prod, -State.one_prod_one, one] using (State.isSelfPairedNoise_one.map f).le_one (State.app_mem_map f one), by simp⟩
  refine ⟨H₁, H₂, p, q, le_of_eq_of_le ?_ (le.trans_eq ?_)⟩
  · rw [Weights.loc, ← Δ.term_move (Ω' := A.toSpace.prod B) fun i => gate (f i), ← State.flag_shear (State.pull ..), ker,
      State.flag_prod (Y := 1), State.flag_bot, Δ.term_eq ((is_one' _ A).oplus Flag.is_zero)]
    simp only [W.dil_oplus]
    rfl
  · rw [← Δ.term_eq Flag.is_zero, Δ.term_zero, add_zero, ← Δ.loc_one (ξ := ξ), Weights.loc, Δ.term_eq (is_one' _ A), add_assoc]
    rfl

def Tight (ξ : I → ℝ) (Y : (W.generic I).State A) : Prop := Y.StateTrueHeightLE ξ (C.loc ξ Y - (C.av ξ).pair Y)

theorem tight_average : C.Tight ξ (C.av ξ) := Flag.RepresentsFlag.ht_of_translateAverage (C.av_is_translateAverage ξ) C.isTame

theorem ht_shift (h : Y.StateTrueHeightLE ξ H) (e : Y.flag + (W.generic I).one A b = Y'.flag) :
    Y'.StateTrueHeightLE ξ (H + C.loc ξ Y' - C.loc ξ Y - b * (C.av ξ).dim) := by
  simpa only [e, add_zero, C.one_loc] using! Flag.FlagTrueHeightLE.add_loc h (Flag.neutral_one b).ht C.isTame

variable {C} in
theorem Tight.smul (h : C.Tight ξ Y) (p : 0 ≤ a) : C.Tight ξ (a • Y) := (State.StateTrueHeightLE.smul h p).mono <| by
  rw [State.pair_smul p, mul_sub]
  exact sub_le_sub_right (Flag.loc_smul C.isTame p).ge _

variable {C} in
theorem Tight.cut (h : C.Tight ξ Y) (p : 0 ≤ u) : C.Tight ξ (Y ⊓ u • 1) ∧ C.Tight ξ (Y.above u) := by
  obtain ⟨H₁, H₂, a, b, le⟩ := Maps.split (C := C) (C' := C) C.maps_self h (State.ht_one.smul p)
  rw [show C.loc ξ (u • 1) = _ from (congrArg (Flag.loc · ξ C.flag) (State.flag_smul_one p)).trans (C.one_loc u)] at le
  simp only [State.map_id, State.pull_id] at a b le
  replace b := C.ht_shift (Y' := Y.above u) (b := -u) b (by
    simp [← State.above_add, Flag.smul_one p, (Y.above u).isState.add_one_add_one])
  have e := Y.pair_cut (C.av ξ) u
  simp only [State.pair_comm _ (C.av ξ)] at e
  exact ⟨a.mono (by linarith [C.deg_le_pair b]), b.mono (by linarith [C.deg_le_pair a])⟩

theorem deg_le_above (h : N.StateTrueHeightLE ξ H) (le : N ≤ 1) (hu : 0 ≤ u) : C.loc ξ N - H - u * N.dim ≤ ((C.av ξ).above u).dim := by
  linarith [C.deg_le_pair h, State.pair_le_above (Y := C.av ξ) le hu]

structure IsPiece (ξ : I → ℝ) (u : I.K) (N : (W.generic I).State A) : Prop where
  pos : 0 < u
  isSelfPairedNoise : N.IsSelfPairedStateNoise
  ht : N.StateTrueHeightLE ξ (C.loc ξ N - u * N.dim - ((C.av ξ).above u).dim)

variable {C} in
theorem IsPiece.isLayer (h : C.IsPiece ξ u N) : (C.av ξ).IsLayer u N :=
  (State.isLayer_iff h.pos).2 ⟨h.isSelfPairedNoise, le_antisymm (State.pair_le_above h.isSelfPairedNoise.le_one h.pos.le) (by linarith [C.deg_le_pair h.ht])⟩

theorem exists_piece_is (ξ : I → ℝ) {r v} (_hr : I.IsTameRepresentative r b) (_le : C.weight.total ≤ b) (hv : I.IsTameRepresentative v u) (pos : 0 < u) :
    ∃ N, C.IsPiece ξ u N ∧ N.RepresentsState fun i => W.piece (I.U i) (r i) (v i) (ξ i) (C.flag i) := by
  unfold Ground.piece
  have best (i) := (W.exists_best (I.U i) (v i) (ξ i) (C.flag i)).choose_spec (I.U_pos i)
  generalize hx : (fun i => (W.exists_best (I.U i) (v i) (ξ i) (C.flag i)).choose) = x
  simp only [funext_iff] at hx
  simp only [hx] at best
  have ex := State.is_excess (C.av_is_translateAverage ξ) hv pos.le
  have a0 : 0 ≤ A.size := State.dim_one (φ := W.generic I) ▸ State.dim_nonneg _
  have n0 (i) : 0 ≤ selfPairingDefectNoise W.toSystem (x i) / I.U i := by have := I.U_pos i; unfold selfPairingDefectNoise; positivity
  have tiny : I.Tiny fun i => W.pieceErr (I.U i) (v i) (ξ i) (C.flag i) (x i) := Index.tiny_iff.2 fun t ht one => by
    have t0 : 0 < I.st t := one_pos.trans_le (I.is_one.le ht.is (.of_forall one))
    obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt (inv_pos.2 t0) (1 + (u + A.size))
    obtain ⟨w, δ, w0, δ0, le, p, q⟩ := exists_approx_layer_above (C.av ξ) pos.le ε0
    obtain ⟨y, h, s, hh, k⟩ := (((C.tight_average (ξ := ξ)).cut w0).2.cut δ0.le).1.smul (inv_nonneg.2 δ0.le)
    generalize δ⁻¹ • ((C.av ξ).above w ⊓ δ • 1) = S at *
    have e := ((is_selfPairingDefectNoise s le).add (I.is_zero.max (((hh.sub (C.is_loc ξ s)).add (hv.mul (s.pair (is_one' _ A)))).add ex))).add
      (Index.is_zero_iff.2 (I.tame_const 1).div_U)
    filter_upwards [k, e.eventually_lt (ht.is.inv t0.ne') (lt_of_le_of_lt (by
      rw [add_zero, add_mul, one_mul, abs_of_nonneg (a := S.dim - _) (sub_nonneg.2 (State.pair_mono le_rfl le))]
      exact add_le_add p (max_le (by positivity) (by linarith [show u * S.flag.pair (1 : (W.generic I).State A).flag = u * S.dim from rfl]))) lt)]
      with i k l
    rw [abs_of_nonneg (a := W.pieceErr ..) (add_nonneg (n0 i) (le_max_left _ _)), ← le_inv_mul_iff₀ (one_pos.trans_le (one i)), mul_one]
    refine (((best i).2 _ k.1).trans ?_).trans l.le
    unfold Ground.pieceErr
    grw [(div_le_iff₀ (unit_pos ξ i)).2 k.2]
  obtain ⟨N, n, s⟩ := exists_isSelfPairedStateNoise (φ := W.generic I) (A := A) (y := x)
    (tiny.of_le (.of_forall fun i => (abs_of_nonneg (n0 i)).trans_le (le_add_of_nonneg_right (le_max_left _ _))))
  have e := (((C.is_loc ξ s).sub (hv.mul (s.pair (is_one' _ A)))).sub ex).add (Index.is_zero_iff.2 tiny)
  rw [add_zero] at e
  refine ⟨N, ⟨pos, n, x, _, s, e, .of_forall fun i => ⟨(best i).1, (div_le_iff₀ (unit_pos ξ i)).1 ?_⟩⟩, s⟩
  have : 0 + _ ≤ W.pieceErr (I.U i) (v i) (ξ i) (C.flag i) (x i) := add_le_add (n0 i) (le_max_right _ _)
  linarith


end Marks
end FiniteCoverTheory.DivisibilityMarkings
