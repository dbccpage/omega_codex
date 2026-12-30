import Gln.ArtinConjecture.GaloisFields.PadicGroups.TestFunctionsFixed.WhittakerSmooth
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedLocalTestFunctions
open ArtinGalois.EllipticWhittakerLocal

section chars
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem cc_tw' {σ τ : LocalCorrespondence.Irr x n} {χ ω : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) (hω : σ.IsCentralCharacter ω) : τ.IsCentralCharacter (χ ^ n * ω) := by
  intro z b
  obtain ⟨e, he⟩ := h
  have := he (RamanujanSelberg.blockScalarDiagonal n z) (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this, hω, ArtinGaloisProofs.FamilyCount.det_scalar_matrix, map_smul, LinearEquiv.apply_symm_apply, smul_smul]
  congr 1
  simp [MonoidHom.mul_apply, MonoidHom.pow_apply]

theorem cm_unr (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ) (A : Matrix (Fin n) (Fin n) x.K) (h : ‖A.det‖ = 1) :
    cm χ A = 1 := by
  have h' : A.det ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  unfold cm; rw [dif_pos h', hχ _ (by simpa using h), Units.val_one]

theorem unramifiedCharacter_inv {χ : x.Kˣ →* ℂˣ} (hχ : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ) : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ⁻¹ := by
  intro a ha; rw [MonoidHom.inv_apply, hχ a ha, inv_one]

theorem norm_det_inv (A : Matrix (Fin n) (Fin n) x.K) (h : ‖A.det‖ = 1) : ‖(A⁻¹).det‖ = 1 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, h, inv_one]

theorem cm_smul (χ : x.Kˣ →* ℂˣ) (z : x.Kˣ) (s : Matrix (Fin n) (Fin n) x.K) :
    cm χ ((z : x.K) • s) = (χ z : ℂ) ^ n * cm χ s := by
  unfold cm
  by_cases hs : s.det ≠ 0
  · have h2 : ((z : x.K) • s).det ≠ 0 := by
      rw [det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero _ z.ne_zero) hs
    rw [dif_pos h2, dif_pos hs]
    have : Units.mk0 ((z : x.K) • s).det h2 = z ^ n * Units.mk0 s.det hs := by
      ext; simp
    rw [this, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  · have h2 : ¬ ((z : x.K) • s).det ≠ 0 := by
      rw [det_smul]; push_neg at hs ⊢; simp [hs]
    rw [dif_neg h2, dif_neg hs, mul_zero]

theorem norm_cm (χ χ₀ : x.Kˣ →* ℂˣ) (h : ∀ z, ‖(χ z : ℂ)‖ = ‖(χ₀ z : ℂ)‖) (s : Matrix (Fin n) (Fin n) x.K) :
    ‖cm χ s‖ = ‖cm χ₀ s‖ := by
  unfold cm; split_ifs with hs
  · exact h _
  · rfl

theorem norm_chi_eq {n : ℕ} {χ χ₀ ω₀ ω ω' : x.Kˣ →* ℂˣ} (h1 : ∀ z, ω z = ω₀ z * χ z ^ (n + 1))
    (h2 : ∀ z, ω' z = ω₀ z * χ₀ z ^ (n + 1)) (hu : ∀ z, ‖(ω z : ℂ)‖ = 1) (hu' : ∀ z, ‖(ω' z : ℂ)‖ = 1) (z : x.Kˣ) :
    ‖(χ z : ℂ)‖ = ‖(χ₀ z : ℂ)‖ := by
  have a1 := hu z; have a2 := hu' z
  rw [h1, Units.val_mul, norm_mul, Units.val_pow_eq_pow_val, norm_pow] at a1
  rw [h2, Units.val_mul, norm_mul, Units.val_pow_eq_pow_val, norm_pow] at a2
  have hw : ‖(ω₀ z : ℂ)‖ ≠ 0 := by rw [norm_ne_zero_iff]; exact Units.ne_zero _
  have : ‖(χ z : ℂ)‖ ^ (n + 1) = ‖(χ₀ z : ℂ)‖ ^ (n + 1) := by
    apply mul_left_cancel₀ hw; rw [a1, a2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (Nat.succ_ne_zero n)).mp this
end chars

section split
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem bdd_of_test (Q : QS G) {n : ℕ} {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hT : Q.Test ω Φ) (hω : ∀ z, ‖(ω z : ℂ)‖ = 1) : ∃ B : ℝ, ∀ s, ‖Φ s‖ ≤ B := by
  obtain ⟨⟨V, hV, hinv⟩, ⟨C, hC, hCu, hsupp⟩, hz⟩ := hT
  have hcont : ContinuousOn (fun s => ‖Φ s‖) C := by
    intro c hc
    have hu := hCu c hc
    have hm : ContinuousAt (fun M : Matrix (Fin n) (Fin n) Q.x.K => c⁻¹ * M) c :=
      (continuous_const.mul continuous_id).continuousAt
    have h1 : c⁻¹ * c = 1 := Matrix.nonsing_inv_mul c hu
    have hS : {M : Matrix (Fin n) (Fin n) Q.x.K | c⁻¹ * M ∈ V ∧ IsUnit (c⁻¹ * M).det} ∈ 𝓝 c := by
      have := hm.preimage_mem_nhds (by rw [h1]; exact Filter.inter_mem hV nhd_unit)
      exact this
    have hev : ∀ᶠ M in 𝓝 c, ‖Φ c‖ = ‖Φ M‖ := by
      filter_upwards [hS] with M hM
      have := hinv c 1 (c⁻¹ * M) (mem_of_mem_nhds hV) hM.1 (by simp) hM.2
      have hi : (1 : Matrix (Fin n) (Fin n) Q.x.K)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
      rw [← this, hi, one_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv c hu, one_mul]
    exact (continuousAt_const.congr hev).continuousWithinAt
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hcont
  refine ⟨max B 0, fun s => ?_⟩
  by_cases hs : Φ s = 0
  · rw [hs, norm_zero]; exact le_max_right _ _
  · obtain ⟨_, z, hzC⟩ := hsupp s hs
    have e1 := hz z s
    have : ‖Φ s‖ = ‖Φ ((z : Q.x.K) • s)‖ := by rw [e1, norm_mul, hω, one_mul]
    rw [this]
    have := hB _ hzC
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)

theorem inv_tw (Q : QS G) {n : ℕ} (χ : Q.x.Kˣ →* ℂˣ) (hχ : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ) {Φ₀ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    {V : Set (Matrix (Fin n) (Fin n) Q.x.K)}
    (hinv : ∀ s g₁ g₂, g₁ ∈ V → g₂ ∈ V → IsUnit g₁.det → IsUnit g₂.det → Φ₀ (g₁⁻¹ * s * g₂) = Φ₀ s)
    (s g₁ g₂ : Matrix (Fin n) (Fin n) Q.x.K) (h1 : g₁ ∈ V) (h2 : g₂ ∈ V) (n1 : ‖g₁.det‖ = 1) (n2 : ‖g₂.det‖ = 1) :
    cm χ⁻¹ (g₁⁻¹ * s * g₂) * Φ₀ (g₁⁻¹ * s * g₂) = cm χ⁻¹ s * Φ₀ s := by
  have u1 : IsUnit g₁.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at n1; exact zero_ne_one n1)
  have u2 : IsUnit g₂.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at n2; exact zero_ne_one n2)
  rw [hinv s g₁ g₂ h1 h2 u1 u2, cm_mul, cm_mul, cm_unr _ (unramifiedCharacter_inv hχ) _ (norm_det_inv _ n1),
    cm_unr _ (unramifiedCharacter_inv hχ) _ n2, one_mul, mul_one]
end split
end ArtinGaloisProofs.TwistedLocalTestFunctions
