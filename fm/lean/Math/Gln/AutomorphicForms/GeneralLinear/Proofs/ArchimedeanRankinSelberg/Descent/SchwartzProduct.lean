import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Descent.TemperateShear

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentSchwartzFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {VA VB VC VD : Type}
  [NormedAddCommGroup VA] [NormedSpace ℝ VA] [FiniteDimensional ℝ VA] [NormedAddCommGroup VB] [NormedSpace ℝ VB] [FiniteDimensional ℝ VB]
  [NormedAddCommGroup VC] [NormedSpace ℝ VC] [FiniteDimensional ℝ VC] [NormedAddCommGroup VD] [NormedSpace ℝ VD] [FiniteDimensional ℝ VD]

def MM (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (χ : 𝕜 → 𝕜) (α : 𝕜 → ℂ) (ρ : VB → ℂ) (η : VC → ℂ) (t : VA × VB × VC) : ℂ :=
  α (pr t.1) * ρ t.2.1 * η (-(sc (χ (pr t.1)) t.2.2))

lemma contDiff_MM (pr : VA →L[ℝ] 𝕜) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (χ : 𝕜 → 𝕜) (α : 𝕜 → ℂ) (ρ : VB → ℂ) (η : VC → ℂ)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hα : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (MM pr sc χ α ρ η) := by
  unfold MM
  have p1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : VA × VB × VC => pr t.1) := pr.contDiff.comp contDiff_fst
  have p2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : VA × VB × VC => t.2.1) := contDiff_fst.comp contDiff_snd
  have p3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : VA × VB × VC => t.2.2) := contDiff_snd.comp contDiff_snd
  have p4 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : VA × VB × VC => sc (χ (pr t.1)) t.2.2) := (sc.contDiff.comp (hχ.comp p1)).clm_apply p3
  exact ((hα.comp p1).mul (hρ.comp p2)).mul (hη.comp p4.neg)

lemma hasCompactSupport_MM (pr : VA →L[ℝ] 𝕜) (hpr : ∀ A, ‖A‖ ≤ ‖pr A‖) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (hsc : ∀ z w v, sc z (sc w v) = sc (z * w) v) (hs1 : ∀ v, sc 1 v = v)
    (χ : 𝕜 → 𝕜) (α : 𝕜 → ℂ) (ρ : VB → ℂ) (η : VC → ℂ) (h0 : (0 : 𝕜) ∉ tsupport α) (hχ : ∀ z ∈ tsupport α, χ z = z⁻¹)
    (hα : HasCompactSupport α) (hρ : HasCompactSupport ρ) (hη : HasCompactSupport η) : HasCompactSupport (MM pr sc χ α ρ η) := by
  obtain ⟨R1, p1, b1⟩ := bd_of α hα
  obtain ⟨R2, p2, b2⟩ := bd_of ρ hρ
  obtain ⟨R3, p3, b3⟩ := bd_of η hη
  refine HasCompactSupport.intro (isCompact_closedBall (0 : VA × VB × VC) (max R1 (max R2 (‖sc‖ * R1 * R3)))) ?_
  rintro ⟨A, B, C⟩ ht
  by_contra hne
  apply ht
  unfold MM at hne
  have n1 : α (pr A) ≠ 0 := fun h => hne (by simp [h])
  have n2 : ρ B ≠ 0 := fun h => hne (by simp [h])
  have n3 : η (-(sc (χ (pr A)) C)) ≠ 0 := fun h => hne (by simp [h])
  have hz := subset_tsupport α n1
  have z0 : pr A ≠ 0 := fun h => h0 (h ▸ hz)
  have eC : C = sc (pr A) (sc (χ (pr A)) C) := by rw [hsc, hχ _ hz, mul_inv_cancel₀ z0, hs1]
  have nC : ‖C‖ ≤ ‖sc‖ * R1 * R3 := by
    rw [eC]
    calc _ ≤ ‖sc‖ * ‖pr A‖ * ‖sc (χ (pr A)) C‖ := sc.le_opNorm₂ _ _
      _ ≤ _ := by
        have := b3 _ n3
        rw [norm_neg] at this
        gcongr
        exact b1 _ n1
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def]
  exact max_le_max ((hpr A).trans (b1 _ n1)) (max_le_max (b2 _ n2) nC)

lemma abs (hsten : SchwartzTensorProduct) (pr : VA →L[ℝ] 𝕜) (hpr : ∀ A, ‖A‖ ≤ ‖pr A‖) (sc : 𝕜 →L[ℝ] VC →L[ℝ] VC) (hsc : ∀ z w v, sc z (sc w v) = sc (z * w) v) (hs1 : ∀ v, sc 1 v = v)
    (m : VC →L[ℝ] VB →L[ℝ] VD) (α : 𝕜 → ℂ) (ρ : VB → ℂ) (η : VC → ℂ) (Θ : 𝓢(VD, ℂ)) (a1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α) (a2 : HasCompactSupport α) (a3 : (0 : 𝕜) ∉ tsupport α)
    (r1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ) (r2 : HasCompactSupport ρ) (e1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (e2 : HasCompactSupport η) :
    ∃ X : 𝓢(VA × VB × VC × VD, ℂ), ∀ A u v h, X (A, u, -(sc (pr A) v), h - m v u) = α (pr A) * ρ u * η v * Θ h := by
  obtain ⟨χ, c1, c2, c3⟩ := chi_ex α a2 a3
  obtain ⟨Z, hZ⟩ := hsten _ _ ((hasCompactSupport_MM pr hpr sc hsc hs1 χ α ρ η a3 c3 a2 r2 e2).toSchwartzMap (contDiff_MM pr sc χ α ρ η c1 a1 r1 e1)) Θ
  refine ⟨SchwartzMap.compCLM ℂ (hasTemperateGrowth_ph pr sc m χ c1 c2) (exists_norm_le_mul_one_add_norm_ph_pow pr sc m χ c1.continuous c2) Z, fun A u v h => ?_⟩
  rw [SchwartzMap.compCLM_apply, Function.comp_apply, shear_apply₂, hZ]
  show MM pr sc χ α ρ η _ * _ = _
  unfold MM
  by_cases hz : pr A ∈ tsupport α
  · have z0 : pr A ≠ 0 := fun h => a3 (h ▸ hz)
    have e : sc (χ (pr A)) (-(sc (pr A) v)) = -v := by
      rw [map_neg, hsc, c3 _ hz, inv_mul_cancel₀ z0, hs1]
    simp only [e, neg_neg, map_neg, ContinuousLinearMap.neg_apply, sub_neg_eq_add, sub_add_cancel]
  · have : α (pr A) = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [this]

end GeneralLinearForms.Proofs₂.DescentSchwartzFunction
