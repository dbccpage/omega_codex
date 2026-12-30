import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Chain
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ConvolutionAction

noncomputable section
namespace GeneralLinearForms.Arcs.MajorArcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open TwistedChainBound RecursiveChain

def ch (y : Fin (n + 1) → Adele E) (g : GA (n + 1) E) : ℂ := psi (g.1 (.last n) ⬝ᵥ y)
def S (Ψ : GA (n + 1) E → ℂ) (y : Fin (n + 1) → Adele E) (f : GA (n + 1) E → ℂ) : ℂ := ∫ g, Ψ g * ch y g * f g ∂.haar

@[fun_prop] lemma cont_psi {X : Type} [TopologicalSpace X] {f : X → Adele E} (h : Continuous f) : Continuous fun x => (psi (f x) : ℂ) :=
  continuous_coe_psi.comp h
@[fun_prop] lemma cont_row {X : Type} [TopologicalSpace X] {f : X → GA r E} (h : Continuous f) (i : Fin r) : Continuous fun x => (f x).1 i :=
  continuous_pi fun j => (Units.continuous_val.comp h).matrix_elem _ j
@[fun_prop] lemma continuous_majorArcChar_comp {X : Type} [TopologicalSpace X] {y : X → Fin (n + 1) → Adele E} {f : X → GA (n + 1) E} (h' : Continuous y)
    (h : Continuous f) : Continuous fun x => ch (y x) (f x) := cont_psi ((cont_row h _).dotProduct h')
@[fun_prop] lemma cont_mulVec {X : Type} [TopologicalSpace X] {y : X → Fin r → Adele E} {f : X → GA r E} (h : Continuous f)
    (h' : Continuous y) : Continuous fun x => (f x).1 *ᵥ y x := (Units.continuous_val.comp h).matrix_mulVec h'
@[simp] lemma norm_majorArcChar (y : Fin (n + 1) → Adele E) (g : GA (n + 1) E) : ‖ch y g‖ = 1 := Circle.norm_coe _

lemma majorArcChar_mul_right (y : Fin (n + 1) → Adele E) (g x : GA (n + 1) E) : ch y (g * x) = ch (x.1 *ᵥ y) g := by
  simp only [ch]
  congr 2
  rw [Units.val_mul, dotProduct_mulVec]; rfl

lemma bruhat_cutoff (D : Data E n) : Bruhat (adelicCutoffFunction D) := by
  refine Bruhat.of_slices (N := 1) one_ne_zero (fun y hy i => ?_) (fun y u hu => ?_) fun y => ?_
  · rw [Nat.cast_one, one_mul]
    by_contra e
    exact hy (if_neg fun h => e (h i))
  · have a : ∀ i, arch (u i) = 0 := fun i => norm_le_zero_iff.1 (hu i).1
    have b : ∀ i, y i + u i ∈ integral E ↔ y i ∈ integral E := fun i =>
      add_mem_cancel_right (integral_of_multiple (hu i).2)
    simp [adelicCutoffFunction, a, b]
  · by_cases h : ∀ i, y i ∈ integral E
    · exact ⟨D.α, fun u => by simp [adelicCutoffFunction, withArch_mem_integral, h, arch_withArch]⟩
    · exact ⟨0, fun u => by simp only [adelicCutoffFunction, withArch_mem_integral, if_neg h]; rfl⟩

lemma ker_vec (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (y b : Fin r → Adele E) (x : GA r E) :
    ker c φ R (vecMulVec y b) x = ker c φ R 0 x * psi (b ⬝ᵥ x.1 *ᵥ y) := by
  have : (vecMulVec y b * x.1).trace = b ⬝ᵥ x.1 *ᵥ y := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]
  simp only [ker, this, Matrix.zero_mul, trace_zero, AddChar.map_zero_eq_one, Circle.coe_one]
  ring

variable {Ψ k f : GA (n + 1) E → ℂ}

lemma S_act (hΨ : Integrable Ψ .haar) (hk : Integrable k .haar) (hf : Bc f) (y : Fin (n + 1) → Adele E) :
    S Ψ y (act k f) = ∫ p : GA (n + 1) E × GA (n + 1) E, Ψ p.1 * k p.2 * f (p.1 * p.2) * ch y p.1 ∂(Measure.haar.prod .haar) := by
  rw [integral_prod _ ((ActionOperators.int_prod hΨ hk hf).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (by simp)))]
  simp only [S, act, ← integral_const_mul]
  congr 1; ext g; congr 1; ext x; ring

lemma S_conv (hΨ : Integrable Ψ .haar) (hk : Integrable k .haar) (hf : Bc f) (y : Fin (n + 1) → Adele E) :
    S (fun g => ∫ x, Ψ (g * x⁻¹) * k x ∂.haar) y f =
      ∫ p : GA (n + 1) E × GA (n + 1) E, Ψ p.1 * k p.2 * f (p.1 * p.2) * ch (p.2.1 *ᵥ y) p.1 ∂(Measure.haar.prod .haar) := by
  have i := (ActionOperators.int_prod hΨ hk hf).mul_bdd (c := 1) (g := fun p => ch (p.2.1 *ᵥ y) p.1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall (by simp))
  have m := measurePreserving_div_prod (Measure.haar : Measure (GA (n + 1) E)) Measure.haar
  have e := integral_map m.measurable.aemeasurable (m.map_eq.symm ▸ i.aestronglyMeasurable)
  rw [m.map_eq] at e
  refine Eq.trans ?_ (e.trans (integral_prod _ (m.integrable_comp_of_integrable i))).symm
  simp only [S, ← integral_mul_const, Function.comp, ← majorArcChar_mul_right, div_eq_mul_inv, inv_mul_cancel_right]
  congr 1; ext g; congr 1; ext x; ring

lemma sep (D : Data E n) (c : Place E → ℂ) (R : ℂ) (hΨ : Integrable Ψ .haar) (hk : Integrable (ker c D.φ R 0) .haar) (hf : Bc f)
    (y : Fin (n + 1) → Adele E) {B : Set (Fin (n + 1) → Adele E)} (hB : volume B < ⊤)
    (hs : ∀ x y', ker c D.φ R 0 x ≠ 0 → adelicCutoffFunction D (y' - x.1 *ᵥ y) ≠ 0 → y' ∈ B) {K : (Fin (n + 1) → Adele E) → ℝ} (hK : Integrable K)
    (h : ∀ y' ∈ B, ∀ b, ‖transform (adelicCutoffFunction D) b‖ * ‖S Ψ y' (act (ker c D.φ R (vecMulVec y (-b))) f)‖ ≤ K b) :
    ‖S (fun g => ∫ x, D.cut ((g * x⁻¹).1 (.last n)) * Ψ (g * x⁻¹) * ker c D.φ R 0 x ∂.haar) y f‖ ≤ (∫ b, K b) * volume.real B := by
  obtain ⟨c1, C, c2⟩ := isBoundedContinuous_cut_lastRow D
  have := isAddHaar_pi (F := E) (ι := Fin (n + 1))
  have ac := continuous_cutoff D
  obtain ⟨A, hA⟩ := ac.bounded_above_of_compact_support (hasCompactSupport_cutoff₂ D)
  rw [S_conv (Ψ := fun g => D.cut (g.1 (.last n)) * Ψ g) (hΨ.bdd_mul c1.aestronglyMeasurable (.of_forall c2)) hk hf]
  set k := ker c D.φ R 0
  have iH := ActionOperators.int_prod hΨ hk hf
  have e1 : ∀ p : GA (n + 1) E × GA (n + 1) E, D.cut (p.1.1 (.last n)) * Ψ p.1 * k p.2 * f (p.1 * p.2) * ch (p.2.1 *ᵥ y) p.1 =
      ∫ y' in B, Ψ p.1 * k p.2 * f (p.1 * p.2) * 1 * (adelicCutoffFunction D (y' - p.2.1 *ᵥ y) * ch y' p.1) := fun p => by
    by_cases h0 : k p.2 = 0
    · simp [h0]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y' hy' => by
      rw [not_not.1 fun e => hy' (hs _ y' h0 e)]; simp, integral_const_mul, ← integral_add_right_eq_self _ (p.2.1 *ᵥ y), cut_eq]
    simp only [add_sub_cancel_right, ch, dotProduct_add, coe_psi_add, ← mul_assoc, integral_mul_const]
    ring
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB⟩
  simp only [e1]
  rw [integral_integral_swap ((iH.mul_prod (integrable_const 1)).mul_bdd (c := A) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun p => by simpa using hA _))]
  refine norm_setIntegral_le_of_norm_le_const hB fun y' hy' => ?_
  have e2 : ∀ p : GA (n + 1) E × GA (n + 1) E, Ψ p.1 * k p.2 * f (p.1 * p.2) * 1 * (adelicCutoffFunction D (y' - p.2.1 *ᵥ y) * ch y' p.1) =
      ∫ b, Ψ p.1 * k p.2 * f (p.1 * p.2) * transform (adelicCutoffFunction D) b * (psi (y' ⬝ᵥ b) * psi (-b ⬝ᵥ p.2.1 *ᵥ y) * ch y' p.1) := fun p => by
    have := (bruhat_cutoff D).inversion (-(y' - p.2.1 *ᵥ y))
    rw [neg_neg, transform] at this
    rw [← this, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext b
    rw [← coe_psi_add, neg_dotProduct, neg_neg, sub_dotProduct, neg_dotProduct, dotProduct_comm b, sub_eq_add_neg]
    ring
  simp only [e2]
  rw [integral_integral_swap ((iH.mul_prod (bruhat_cutoff D).dual.integrable).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun p => by simp))]
  refine norm_integral_le_of_norm_le hK (.of_forall fun b => le_of_eq_of_le ?_ (h y' hy' b))
  have ik : Integrable (ker c D.φ R (vecMulVec y (-b))) .haar := by
    rw [funext (ker_vec c D.φ R y (-b))]
    exact hk.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => by simp)
  rw [S_act hΨ ik hf, ← mul_one ‖transform _ b‖, ← Circle.norm_coe (psi (y' ⬝ᵥ b)), ← norm_mul, ← norm_mul, ← integral_const_mul]
  congr 2; ext p
  rw [ker_vec]; ring

def box (c : E) (M : ℝ) : Set (Fin r → Adele E) := {y | ∀ i, algebraMap E _ c * y i ∈ cube E M}

lemma vol_box {c : E} (hc : c ≠ 0) (M : ℝ) : volume (box c M : Set (Fin r → Adele E)) = volume (cube E M) ^ r := by
  have : (box c M : Set (Fin r → Adele E)) = Set.univ.pi fun _ => (diag (Units.mk0 c hc))⁻¹ • cube E M := by
    ext y; simp [box, GaussianFoundations.Ideles.mem_smul, diag_val]
  rw [this, volume_pi_pi]
  simp [volume_smul, inorm_diag]

lemma box_step (D : Data E n) : ∃ C ≥ (1 : ℝ), ∀ (a : Place E → ℂ) (R : ℂ) (c : E) (M : ℝ), algebraMap E _ c ∈ cube E M → ∀ y ∈ box c M, ∀ x y',
    ker a D.φ R 0 x ≠ 0 → adelicCutoffFunction D (y' - x.1 *ᵥ y) ≠ 0 → y' ∈ box c (C * M) := by
  obtain ⟨T, hT⟩ := D.bump.2.1.isCompact.exists_bound_of_continuousOn continuousOn_id
  refine ⟨1 + (n + 1) * |T|, by simp; positivity, fun a R c M hc y hy x y' h1 h2 i => ?_⟩
  rw [ker_zero] at h1
  have x1 : ∀ i j, x.1 i j ∈ integral E := by by_contra e; exact h1 (if_neg e)
  rw [if_pos x1] at h1
  have x2 : ∀ j, ‖arch (x.1 i j)‖ ≤ |T| := fun j => ((norm_le_pi_norm (realMat x.1) (i, j)).trans
    (hT _ (subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h1))))).trans (le_abs_self T)
  have z1 : ∀ i, (y' - x.1 *ᵥ y) i ∈ integral E := by by_contra e; exact h2 (if_neg e)
  rw [adelicCutoffFunction, if_pos z1] at h2
  have z2 := (norm_le_pi_norm _ i).trans (D.ball _ h2)
  have e : algebraMap E _ c * y' i = algebraMap E _ c * (y' - x.1 *ᵥ y) i + ∑ j, x.1 i j * (algebraMap E _ c * y j) := by
    simp only [Pi.sub_apply, mulVec, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]; simp
  have M0 : 0 ≤ M := (norm_nonneg _).trans hc.1
  rw [e]
  refine ⟨?_, add_mem (mul_mem hc.2 (z1 i)) (sum_mem fun j _ => mul_mem (x1 i j) (hy j).2)⟩
  rw [map_add, map_mul, map_sum]
  refine (norm_add_le_of_le (norm_mul_le_of_le hc.1 z2) (norm_sum_le_of_le _ (n := fun _ => |T| * M) fun j _ => ?_)).trans_eq (by simp; ring)
  rw [map_mul]
  exact norm_mul_le_of_le (x2 j) (hy j).1

lemma int_hat (D : Data E n) (A : ℝ) : Integrable fun b => ‖transform (adelicCutoffFunction D) b‖ * (1 + ‖fun i => arch (b i)‖) ^ A := by
  obtain ⟨h1, h2, h3⟩ := (bruhat_cutoff D).dual
  have c : Continuous fun b : Fin (n + 1) → Adele E => (1 + ‖fun i => arch (b i)‖) ^ A :=
    Continuous.rpow_const (continuous_const.add (continuous_pi fun i => continuous_arch.comp (continuous_apply i)).norm)
      fun b => .inl (by positivity)
  have : Rapid fun b => transform (adelicCutoffFunction D) b * ((1 + ‖fun i => arch (b i)‖) ^ A : ℝ) := by
    refine ⟨h1.mul (Complex.continuous_ofReal.comp c), h2.imp fun N h => ⟨h.1, fun y hy => h.2 y (left_ne_zero_of_mul hy)⟩, fun k => ?_⟩
    refine (h3 (k + ⌈A⌉₊)).imp fun C h y => le_trans ?_ (h y)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_add, mul_assoc, mul_comm ‖_‖, ← Real.rpow_natCast _ ⌈A⌉₊]
    gcongr
    · simp
    · exact Nat.le_ceil A
  refine this.integrable.norm.congr (.of_forall fun b => ?_)
  simp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma ops_congr (a : ℕ → Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) {ξ ξ' : ℕ → Mat r r E} (i : ℕ) (h : ∀ j < i, ξ j = ξ' j) (f : GA r E → ℂ) :
    ops a φ R ξ i f = ops a φ R ξ' i f := by
  induction i generalizing f with
  | zero => rfl
  | succ i ih => rw [ops, ops, h i i.lt_succ_self, ih fun j hj => h j (by omega)]

end GeneralLinearForms.Arcs.MajorArcs
