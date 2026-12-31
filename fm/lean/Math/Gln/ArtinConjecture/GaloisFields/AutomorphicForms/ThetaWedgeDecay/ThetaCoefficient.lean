import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaWedgeDecay.Invariance
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Vanishing
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizDecay
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy ArtinGaloisProofs.OmegaIntegrability ArtinGalois.ThetaKernelLeibniz
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def cw (η : X.ValuedDifferentialForm X.q) (a' : FiniteAdelicGeneralLinear₂ K N) (W : X.ι ⊕ Fin X.q → X.H × X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q))
    (d s t : X.δ) (y : X.H) : ℂ :=
  (cst X)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) * sg X * (Pi.single d 1 : X.δ → ℂ) s *
    η y a' (fun i => (W (τ (.inr i))).2) t

def wl (W : X.ι ⊕ Fin X.q → X.H × X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) : X.ι → X.H × X.H :=
  fun i => W (τ (.inl i))

theorem repW (hP : PullbackHasSum) {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) (η : X.ValuedDifferentialForm X.q) (a a' : FiniteAdelicGeneralLinear₂ K N)
    {x y : X.H} (hx : x ∈ X.cone) (hy : y ∈ X.cone) (W : X.ι ⊕ Fin X.q → X.H × X.H) (d : X.δ) :
    omW X φ η a a' (x, y) W d = ∑ τ, ∑ s, ∑ t,
      cw X η a' W τ d s t y * Θf X (αf X P φ a a' s t) (wl X W τ) y x := by
  have hs : ∀ d' : X.δ, Summable fun l => wt X φ η a a' (x, y) W l d' := fun d' =>
    (summable_sum fun τ _ => (summable_omd X hP hPol hφ a a' hx hy _ _ _).mul_left _).congr
      fun l => (wt_apply X φ η a a' (x, y) W l d').symm
  rw [omW_eq_wt, Pi.smul_apply, smul_eq_mul, Pi.tsum_apply (Pi.summable.2 hs)]
  simp_rw [wt_apply]
  rw [Summable.tsum_finsetSum fun τ _ => (summable_omd X hP hPol hφ a a' hx hy _ _ _).mul_left _]
  simp_rw [tsum_mul_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h := (((hP K N X).2 P φ a a' (Pi.single d 1) (η y a' (fun i => (W (τ (.inr i))).2)) hPol hφ).2
    x hx y hy).2 (wl X W τ)
  have e : ∑' l, thetaFormPairedTerm X φ a a' x y (Pi.single d 1) (η y a') l (fun j => W (τ j)) =
      sg X * theta (X.frac P φ a a' (Pi.single d 1) (η y a' (fun i => (W (τ (.inr i))).2))) (X.form x y)
        (fun i => X.formDerivative x y (wl X W τ i)) := h.tsum_eq
  rw [e, theta_bil X hP hPol hφ a a' hx hy (Pi.single d 1) _ (wl X W τ)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [cw, Θf, αf]
  ring

lemma dform_real_smul (x y : X.H) (c : ℝ) (w : X.H × X.H) :
    X.formDerivative x y (c • w) = (c : ℂ) • X.formDerivative x y w := by
  funext i j
  simp only [Setup.formDerivative, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · ring
  · simp

lemma theta_rows {J : Type} [Fintype J] [DecidableEq J] (α : Frac J) (H : J → J → ℂ) (A : J → J → J → ℂ)
    (c : J → ℂ) : theta α H (fun i => c i • A i) = (∏ i, c i) * theta α H A := by
  simp only [theta, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (Matrix.of fun i => Matrix.of (c i • A i) *ᵥ star l) =
      Matrix.of fun i j => c i * (Matrix.of fun i => Matrix.of (A i) *ᵥ star l) i j := by
    ext i j
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [e]
  rw [Matrix.det_mul_column]
  ring

def nw (w : X.ι → X.H × X.H) : X.ι → X.H × X.H := fun i => ‖w i‖⁻¹ • w i

lemma norm_nw_le_one (w : X.ι → X.H × X.H) (i : X.ι) : ‖nw X w i‖ ≤ 1 := by
  simp only [nw, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖w i‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

lemma norm_smul_inv_norm_smul (w : X.H × X.H) : ‖w‖ • (‖w‖⁻¹ • w) = w := by
  by_cases h : w = 0
  · simp [h]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

lemma thetaf_eq_prod_norm_mul_nw (α : Frac X.ι) (w : X.ι → X.H × X.H) (y x : X.H) :
    Θf X α w y x = (∏ i, ((‖w i‖ : ℝ) : ℂ)) * Θf X α (nw X w) y x := by
  have e : (fun i => X.formDerivative x y (w i)) = fun i => ((‖w i‖ : ℝ) : ℂ) • X.formDerivative x y (nw X w i) := by
    funext i
    rw [← dform_real_smul, nw, norm_smul_inv_norm_smul]
  simp only [Θf]
  rw [e, theta_rows]

lemma prod_norm_inl_mul_prod_norm_inr (W : X.ι ⊕ Fin X.q → X.H × X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) :
    (∏ i, ‖W (τ (.inl i))‖) * (∏ i, ‖W (τ (.inr i))‖) = ∏ s, ‖W s‖ := by
  rw [← Fintype.prod_sum_type (fun k => ‖W (τ k)‖), Equiv.prod_comp τ (fun s => ‖W s‖)]

lemma absorb {r : ℝ} (hr : 0 < r) (M n q : ℕ) :
    (max 1 r) ^ n * (max 1 r⁻¹) ^ q * (min r r⁻¹) ^ (M + n + q) ≤ (min r r⁻¹) ^ M := by
  have hm0 : 0 ≤ min r r⁻¹ := le_min hr.le (inv_nonneg.2 hr.le)
  have h1 : max 1 r * min r r⁻¹ ≤ 1 := by
    rcases le_total r 1 with h | h
    · rw [max_eq_left h]
      nlinarith [min_le_left r r⁻¹]
    · rw [max_eq_right h]
      calc r * min r r⁻¹ ≤ r * r⁻¹ := by gcongr; exact min_le_right _ _
        _ = 1 := mul_inv_cancel₀ hr.ne'
  have h2 : max 1 r⁻¹ * min r r⁻¹ ≤ 1 := by
    rcases le_total r⁻¹ 1 with h | h
    · rw [max_eq_left h]
      nlinarith [min_le_right r r⁻¹]
    · rw [max_eq_right h]
      calc r⁻¹ * min r r⁻¹ ≤ r⁻¹ * r := by gcongr; exact min_le_left _ _
        _ = 1 := inv_mul_cancel₀ hr.ne'
  have e : (max 1 r) ^ n * (max 1 r⁻¹) ^ q * (min r r⁻¹) ^ (M + n + q) =
      (min r r⁻¹) ^ M * ((max 1 r * min r r⁻¹) ^ n * (max 1 r⁻¹ * min r r⁻¹) ^ q) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  rw [e]
  have hp : (max 1 r * min r r⁻¹) ^ n * (max 1 r⁻¹ * min r r⁻¹) ^ q ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ (by positivity) h1) (by positivity) (pow_le_one₀ (by positivity) h2)
  calc (min r r⁻¹) ^ M * ((max 1 r * min r r⁻¹) ^ n * (max 1 r⁻¹ * min r r⁻¹) ^ q)
      ≤ (min r r⁻¹) ^ M * 1 := by gcongr
    _ = _ := mul_one _

end ArtinGaloisProofs.OmegaLeibnizDecay
