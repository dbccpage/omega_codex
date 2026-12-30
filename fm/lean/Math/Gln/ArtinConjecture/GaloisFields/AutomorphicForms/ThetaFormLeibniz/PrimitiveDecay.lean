import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormLeibniz.PrimitiveSupport
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z ArtinGalois.QuotientStokesForms
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OmegaLeibnizReindex
open ArtinGalois.ThetaKernelLeibniz

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)
  (φ : Setup.Test (K := K) (N := N)) (η : X.ValuedDifferentialForm X.q) (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H)
  (Ω : FiniteAdelicGeneralLinear₂ K N → X.H × X.H → (X.H × X.H) [⋀^Fin (Fintype.card X.ι + X.q)]→L[ℝ] (X.δ → ℂ))
  (hΩw : ∀ a', ∀ p ∈ X.cone ×ˢ X.cone, ∀ W, ((cN X : ℕ) : ℂ) • omW X φ η a a' p W =
      Ω a' p (fun k => W ((eι X).symm (finSumFinEquiv.symm k))))

lemma cN_cast_ne_zero : ((cN X : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_cN X).ne'

include hΩw in
lemma fderiv_right_eq_cN_smul_fderiv_omW (hx : x ∈ X.cone) {n : ℕ} (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H)
    (a' : FiniteAdelicGeneralLinear₂ K N) {y : X.H} (hy : y ∈ X.cone) (hd : DifferentiableAt ℝ (Ω a') (x, y)) (w : Fin n → X.H) (yv : X.H) :
    fderiv ℝ (Ω a') (x, y) (0, yv) (PrimitiveArgumentVectors X h v w) =
      ((cN X : ℕ) : ℂ) • fderiv ℝ (fun y' => omW X φ η a a' (x, y') (Wof X h v w)) y yv := by
  have heq : (fun y' => omW X φ η a a' (x, y') (Wof X h v w)) =ᶠ[nhds y]
      fun y' => ((cN X : ℕ) : ℂ)⁻¹ • Ω a' (x, y') (PrimitiveArgumentVectors X h v w) := by
    filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hy] with y' hy'
    rw [← wof_comp_eq_primitiveArgumentVectors X h v w, ← hΩw a' (x, y') ⟨hx, hy'⟩, smul_smul, inv_mul_cancel₀ (cN_cast_ne_zero X), one_smul]
  have hda : DifferentiableAt ℝ (fun y' => Ω a' (x, y') (PrimitiveArgumentVectors X h v w)) y := diff_right (Ω a') x y hd _
  rw [heq.fderiv_eq, fderiv_fun_const_smul hda, ContinuousLinearMap.smul_apply, fderiv_right (Ω a') x y hd, smul_smul,
    mul_inv_cancel₀ (cN_cast_ne_zero X), one_smul]

lemma norm_key (k : X.δ) (z : X.δ → ℂ) : ‖cst X • (((cN X : ℕ) : ℂ) • z) k‖ ≤ |cst X| * cN X * ‖z‖ := by
  rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Complex.norm_natCast, mul_assoc]
  gcongr
  exact norm_le_pi_norm z k

include hΩw in
lemma β_decay (hΩs : ∀ a', ContDiffOn ℝ ∞ (Ω a') (X.cone ×ˢ X.cone)) (hx : x ∈ X.cone) {n : ℕ}
    (h : Fintype.card X.ι + X.q = n + (X.q + 1)) (v : Fin (X.q + 1) → X.H) (k : X.δ)
    (hDec : ∀ a', ∀ C ⊆ X.cone, IsCompact C → ∀ M : ℕ, ∃ c : ℝ, ∀ x' ∈ C, ∀ r : ℝ, 0 < r →
      ∀ (W : X.ι ⊕ Fin X.q → X.H × X.H) (y : X.H),
      ‖omW X φ η a a' (x, r • x') W‖ ≤ c * min r r⁻¹ ^ M * ∏ s, ‖W s‖ ∧
      ‖fderiv ℝ (fun y' => omW X φ η a a' (x, y') W) (r • x') y‖ ≤ c * min r r⁻¹ ^ M * (∏ s, ‖W s‖) * ‖y‖) :
    ∀ C ⊆ X.cone, IsCompact C → ∀ a', ∃ c : ℝ, ∀ x' ∈ C, ∀ r : ℝ, 0 < r →
      ‖βL X h v k (Ω a' (x, r • x'))‖ * r ^ n ≤ c * min r r⁻¹ ∧
      ‖fderiv ℝ (fun y => βL X h v k (Ω a' (x, y))) (r • x')‖ * r ^ (n + 1) ≤ c * min r r⁻¹ := by
  intro C hC hCc a'
  obtain ⟨c0, hc0⟩ := hDec a' C hC hCc (n + 2)
  set P := ∏ i, ‖V2 X v i‖ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  set K0 := |cst X| * (cN X : ℝ) * max c0 0 * P with hK0d
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨K0, fun x' hx' r hr => ?_⟩
  have hy : r • x' ∈ X.cone := smul_cone' X hr (hC hx')
  set m := min r r⁻¹ with hm
  have hm0 : 0 ≤ m := le_min hr.le (inv_nonneg.2 hr.le)
  have key2 : ∀ b : ℝ, 0 ≤ b → c0 * m ^ (n + 2) * b ≤ max c0 0 * m ^ (n + 2) * b := fun b hb => by
    gcongr; exact le_max_left _ _
  have hB0 : ‖βL X h v k (Ω a' (x, r • x'))‖ ≤ K0 * m ^ (n + 2) := by
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [β_val X φ η a x Ω hΩw hx h v k a' hy w]
    have h1 := (hc0 x' hx' r hr (Wof X h v w) 0).1
    rw [prod_Wof] at h1
    calc _ ≤ |cst X| * cN X * ‖omW X φ η a a' (x, r • x') (Wof X h v w)‖ := norm_key X k _
      _ ≤ |cst X| * cN X * (max c0 0 * m ^ (n + 2) * ((∏ j, ‖w j‖) * P)) := by
          gcongr; exact h1.trans (key2 _ (by positivity))
      _ = K0 * m ^ (n + 2) * ∏ j, ‖w j‖ := by rw [hK0d]; ring
  obtain ⟨hd, hfd⟩ := β_hasFDeriv X x Ω hΩs hx h v k a' hy
  have hB1 : ‖fderiv ℝ (fun y => βL X h v k (Ω a' (x, y))) (r • x')‖ ≤ K0 * m ^ (n + 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun yv => ?_
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [hfd yv w, βL_apply, fderiv_right_eq_cN_smul_fderiv_omW X φ η a x Ω hΩw hx h v a' hy hd w yv]
    have h1 := (hc0 x' hx' r hr (Wof X h v w) yv).2
    rw [prod_Wof] at h1
    calc _ ≤ |cst X| * cN X * ‖fderiv ℝ (fun y' => omW X φ η a a' (x, y') (Wof X h v w)) (r • x') yv‖ :=
          norm_key X k _
      _ ≤ |cst X| * cN X * (max c0 0 * m ^ (n + 2) * ((∏ j, ‖w j‖) * P) * ‖yv‖) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_right (key2 _ (by positivity)) (norm_nonneg _))
      _ = K0 * m ^ (n + 2) * ‖yv‖ * ∏ j, ‖w j‖ := by rw [hK0d]; ring
  have hmp := min_pow_le hr n
  refine ⟨?_, ?_⟩
  · calc ‖βL X h v k (Ω a' (x, r • x'))‖ * r ^ n ≤ K0 * m ^ (n + 2) * r ^ n := by gcongr
      _ = K0 * (m ^ (n + 2) * r ^ n) := by ring
      _ ≤ K0 * m := by gcongr; exact hmp.1
  · calc ‖fderiv ℝ (fun y => βL X h v k (Ω a' (x, y))) (r • x')‖ * r ^ (n + 1) ≤ K0 * m ^ (n + 2) * r ^ (n + 1) := by
          gcongr
      _ = K0 * (m ^ (n + 2) * r ^ (n + 1)) := by ring
      _ ≤ K0 * m := by gcongr; exact hmp.2

end ArtinGaloisProofs.OmegaLeibnizReindex
