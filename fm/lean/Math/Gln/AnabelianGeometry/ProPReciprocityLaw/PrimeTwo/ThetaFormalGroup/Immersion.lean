import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.ConjugationOnTorusPoints

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix ProP.Family Varieties.Points

theorem lefschetzImmersionAtOrigin : LefschetzImmersionAtOrigin₂ := fun g Ω v c hΩ H => by
  have E := isThetaEmbedding hΩ
  have cross (x β γ) : holomorphicCoord Ω β ((4⁻¹ : ℂ) • periods Ω *ᵥ x) * thetaGerm Ω 1 0 γ x =
      holomorphicCoord Ω γ ((4⁻¹ : ℂ) • periods Ω *ᵥ x) * thetaGerm Ω 1 0 β x := by
    obtain ⟨y, w, hw, rfl⟩ := exists_eq_real_add hΩ x
    obtain ⟨κ, -, hκ⟩ := holomorphicCoord_position hΩ y
    have : (4⁻¹ : ℂ) • (periods Ω *ᵥ fun i => (y i : ℂ)) = position Ω y := by
      rw [position, AddMonoidHom.mk'_apply, LinearMap.map_smul, Reduction.periods_mulVec]
      ext
      simp [Forms.Siegel.ConjugateTorus.period_apply, Forms.Siegel.ConjugateTorus.characteristic,
        Motives.Adelic.toForms, AnalyticThetaSeries.K.per, AnalyticThetaSeries.K.cx, mulVec, dotProduct, mul_add]
    simp only [mulVec_add, hw, add_zero, this, hκ, (thetaGerm_mem hΩ _).2.1 w hw, thetaGerm_ofReal]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ, thetaGerm Ω 1 0 γ 0 ≠ 0 :=
    (Function.ne_iff.1 (Varieties.null_ne_zero hΩ)).imp fun γ => (thetaGerm_ofReal γ 0).trans_ne
  let z := (4⁻¹ : ℂ) • periods Ω *ᵥ v
  have d₁ (β) := (((E.isThetaFunction β).differentiable 0).hasFDerivAt.hasLineDerivAt z)
  have d₂ (β) := ((thetaGerm_mem hΩ β).1 0).differentiableAt.hasFDerivAt.hasLineDerivAt v
  replace H (β) : fderiv ℂ (thetaGerm Ω 1 0 β) 0 v = c * thetaGerm Ω 1 0 β 0 := by
    simpa [thetaForm] using H (Pi.single β 1)
  have wronskian (β) : fderiv ℂ (holomorphicCoord Ω β) 0 z * thetaGerm Ω 1 0 γ 0 =
      fderiv ℂ (holomorphicCoord Ω γ) 0 z * thetaGerm Ω 1 0 β 0 := by
    have := (HasDerivAt.mul (d₁ β) (d₂ γ)).unique ((HasDerivAt.mul (d₁ γ) (d₂ β)).congr_of_eventuallyEq
      (.of_forall fun t => by simpa [z, mulVec_smul, smul_comm t] using cross (t • v) β γ))
    have origin := cross 0 β γ
    simp only [zero_smul, add_zero, H, mulVec_zero, smul_zero] at this origin
    linear_combination this - c * origin
  have origin (β) := cross 0 β γ
  simp only [mulVec_zero, smul_zero] at origin
  have ne : holomorphicCoord Ω γ 0 ≠ 0 := (E.free 0).elim fun β hβ =>
    left_ne_zero_of_mul (origin β ▸ mul_ne_zero hβ hγ)
  simpa [z] using E.immersive 0 z (fderiv ℂ (holomorphicCoord Ω γ) 0 z / holomorphicCoord Ω γ 0) fun β =>
    mul_right_cancel₀ hγ (by rw [wronskian, mul_assoc, origin]; field_simp)

end MainClauses.AnabelianReciprocity.ProP.Two.Model
