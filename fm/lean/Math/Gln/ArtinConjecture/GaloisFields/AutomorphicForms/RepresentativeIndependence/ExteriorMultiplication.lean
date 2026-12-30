import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
set_option autoImplicit false
open Filter
open scoped Topology Kronecker Matrix ContDiff
open Matrix
noncomputable section
namespace ArtinGaloisProofs.WedgeCentralDirection
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.IntertwinerWhittakerLemmas

section hasIntegral_antiholomorphic_mul_gaussian_via_fock
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def ev1 (v : ι → ℂ) : Matrix (Finset ι) (Finset ι) ℂ := ∑ i, v i • eps ℂ i

theorem wedgeBasis_mul_wedgeVector_anticomm (i : ι) (v : ι → ℂ) : eps ℂ i * ev1 v = -(ev1 v * eps ℂ i) := by
  simp only [ev1, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := eq_neg_of_add_eq_zero_left (UnitaryBaseChange.eps_eps (R := ℂ) i j)
  rw [h, smul_neg]

theorem wedgeVector_mul_self (v : ι → ℂ) : ev1 v * ev1 v = 0 := by
  have h : ev1 v * ev1 v = -(ev1 v * ev1 v) := by
    conv_lhs => arg 1; rw [ev1]
    rw [Finset.sum_mul]
    simp only [Matrix.smul_mul, wedgeBasis_mul_wedgeVector_anticomm, smul_neg, Finset.sum_neg_distrib]
    conv_rhs => arg 1; arg 2; rw [ev1]
    simp only [Finset.mul_sum, Matrix.mul_smul]
  have h2 : (2 : ℂ) • (ev1 v * ev1 v) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

theorem wedgeBasis_anticomm_wedgeVector_transpose (i : ι) (a : ι → ℂ) : eps ℂ i * (ev1 a)ᵀ + (ev1 a)ᵀ * eps ℂ i = a i • 1 := by
  simp only [ev1, Matrix.transpose_sum, Matrix.transpose_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [← smul_add, UnitaryBaseChange.eps_iota, if_pos rfl]
  · intro j _ hj; rw [← smul_add, UnitaryBaseChange.eps_iota, if_neg (Ne.symm hj), smul_zero]
  · simp

theorem wedgeVector_transpose_anticomm_wedgeVector (a v : ι → ℂ) : (ev1 a)ᵀ * ev1 v + ev1 v * (ev1 a)ᵀ = (∑ i, v i * a i) • 1 := by
  conv_lhs => arg 1; arg 2; rw [ev1]
  conv_lhs => arg 2; arg 1; rw [ev1]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm, wedgeBasis_anticomm_wedgeVector_transpose, smul_smul]

theorem exteriorMap_mul_wedgeVector (P : Matrix ι ι ℂ) (v : ι → ℂ) : Lam P * ev1 v = ev1 (P *ᵥ v) * Lam P := by
  simp only [ev1, Finset.mul_sum, Matrix.mul_smul, UnitaryBaseChange.Lam_eps, Finset.sum_mul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem exteriorMap_mul_wedgeVector_transpose (P : Matrix ι ι ℂ) (a : ι → ℂ) (h : Pᵀ *ᵥ a = a) : Lam P * (ev1 a)ᵀ = (ev1 a)ᵀ * Lam P := by
  have := congrArg Matrix.transpose (exteriorMap_mul_wedgeVector Pᵀ a)
  rw [h, Matrix.transpose_mul, Matrix.transpose_mul, UnitaryBaseChange.Lam_transpose, Matrix.transpose_transpose] at this
  exact this.symm

end hasIntegral_antiholomorphic_mul_gaussian_via_fock

section sym
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [SimpleTraceFormula.LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} (w : S.CoefficientSystem δ)

theorem hasDerivAt_comp_curve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (x : G) {F : A → V}
    (hF : ContDiff ℝ ∞ F) (hE : ∀ᶠ y in 𝓝 x, φ y = F (S.r y)) (γ : ℝ → G) (h0 : γ 0 = x) (hc : ContinuousAt γ 0) {v : A}
    (hd : HasDerivAt (fun t => S.r (γ t)) v 0) : HasDerivAt (fun t => φ (γ t)) (fderiv ℝ F (S.r x) v) 0 := by
  have h1 : HasFDerivAt F (fderiv ℝ F (S.r x)) (S.r (γ 0)) := by
    rw [h0]; exact (hF.differentiable (by simp) _).hasFDerivAt
  refine (h1.comp_hasDerivAt (0 : ℝ) hd).congr_of_eventuallyEq ?_
  have hc' : Tendsto γ (𝓝 0) (𝓝 x) := h0 ▸ hc
  exact hc'.eventually hE

theorem hasDerivAt_mul_exp_mul_exp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (x : G) {F : A → V}
    (hF : ContDiff ℝ ∞ F) (hE : ∀ᶠ y in 𝓝 x, φ y = F (S.r y)) (X X' : S.g) (b : ℝ) :
    HasDerivAt (fun t => φ (x * S.ex X t * S.ex X' (b * t))) (fderiv ℝ F (S.r x) (S.r x * (X.1 + b • X'.1))) 0 := by
  have e0 : ∀ Z, S.ex Z 0 = 1 := fun Z => S.toLG.ex_zero Z
  refine hasDerivAt_comp_curve x hF hE _ (by simp [e0]) ?_ ?_
  · exact ((continuous_const.mul (S.toLG.ex_cont X)).mul ((S.toLG.ex_cont X').comp (continuous_const.mul continuous_id))).continuousAt
  · simp only [map_mul]
    have h1 := (S.toLG.ex_d X 0).const_mul (S.r x)
    have h2 := (S.toLG.ex_d X' (b * 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul b)
    have h3 := h1.mul h2
    simp only [Function.comp_def, id_eq, mul_zero, e0, map_one, mul_one, one_mul] at h3
    refine h3.congr_deriv ?_
    simp [mul_add, add_comm]

theorem hasDerivAt_mul_exp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : G → V} (x : G) {F : A → V}
    (hF : ContDiff ℝ ∞ F) (hE : ∀ᶠ y in 𝓝 x, φ y = F (S.r y)) (X : S.g) :
    HasDerivAt (fun t => φ (x * S.ex X t)) (fderiv ℝ F (S.r x) (S.r x * X.1)) 0 := by
  simpa [S.toLG.ex_zero] using hasDerivAt_mul_exp_mul_exp x hF hE X X 0

theorem dW_eq_sum_smul_dW_basis (Z : S.g) (a : ι → ℝ) (hZ : Z.1 = ∑ i, a i • (S.Y i).1) : w.dW Z = ∑ i, (a i : ℂ) • w.dW (S.Y i) := by
  ext p q
  obtain ⟨F, hF, hE⟩ := w.sm p q 1
  have h : ∀ X : S.g, w.dW X p q = fderiv ℝ F (S.r 1) X.1 := fun X => by
    have := hasDerivAt_mul_exp (φ := fun y => w.W y p q) 1 hF hE X
    simp only [one_mul, map_one] at this
    exact (w.hasDerivAtCoefficient X p q).unique (by simpa using this)
  rw [h, hZ, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Matrix.smul_apply, h, Complex.real_smul, smul_eq_mul]

end sym
end ArtinGaloisProofs.WedgeCentralDirection
