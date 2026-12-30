import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.SmoothVectors

open Complex Matrix RamanujanSelberg MeasureTheory
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SmoothVectorHahnBanach
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem main : SmoothVectorsStableUnderDerivatives → ContinuousFunctionalOfDerivatives := by
  intro topA k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 τ hU hV ⟨N, C, hC⟩
  have tA := topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV
  have hW : ∀ (w : List (ι × Fin f.n × Fin f.n × Bool)), ∀ v ∈ 𝒱, archVectorDerivWord A w v ∈ 𝒱 ∧ (archVectorDerivWord A w v : G k f.n → ℂ) = archVectorFieldWord A w v := by
    intro w
    induction w with
    | nil => intro v hv; exact ⟨hv, rfl⟩
    | cons p w ih =>
      intro v hv
      obtain ⟨h1, h2⟩ := ih v hv
      obtain ⟨h3, h4, _⟩ := (tA _ h1).2.2 p.1 p.2
      refine ⟨h3, ?_⟩
      show ⇑(vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v)) = lie (jA A p.1) _ (archVectorFieldWord A w v)
      rw [h4, h2]
  have hWl : ∀ (w : List (ι × Fin f.n × Fin f.n × Bool)), ∀ v ∈ 𝒱, ∀ v' ∈ 𝒱, ∀ a : ℂ, archVectorDerivWord A w (a • v + v') = a • archVectorDerivWord A w v + archVectorDerivWord A w v' := by
    intro w
    induction w with
    | nil => intro v _ v' _ a; rfl
    | cons p w ih =>
      intro v hv v' hv' a
      show vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w (a • v + v')) = a • vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v) + vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 (archVectorDerivWord A w v')
      rw [ih v hv v' hv' a]
      exact ((tA _ (hW w v hv).1).2.2 p.1 p.2).2.2.2 _ (hW w v' hv').1 a
  have hfin := List.finite_length_le (ι × Fin f.n × Fin f.n × Bool) N
  set S := hfin.toFinset with hS
  have hz : ∀ w, archVectorDerivWord A w (0 : AdelicBoundedContinuous k f.n) = 0 := by
    intro w
    have := hWl w 0 𝒱.zero_mem 0 𝒱.zero_mem (-1)
    simp only [smul_zero, add_zero] at this
    have h2 : archVectorDerivWord A w (0 : AdelicBoundedContinuous k f.n) = -archVectorDerivWord A w 0 + archVectorDerivWord A w 0 := by simpa using this
    simpa using h2
  let Lm : 𝒱 →ₗ[ℂ] (S → AdelicBoundedContinuous k f.n) :=
    { toFun := fun v w => archVectorDerivWord A w.1 v.1
      map_add' := fun a b => by
        funext w
        have := hWl w.1 a.1 a.2 b.1 b.2 1
        simpa using this
      map_smul' := fun c a => by
        funext w
        have := hWl w.1 a.1 a.2 0 𝒱.zero_mem c
        simpa [hz] using this }
  have hbd : ∀ v : 𝒱, ‖τ v.1‖ ≤ |C| * ‖Lm v‖ := by
    intro v
    have h1 : DerivativeWordsBound A N v.1 ‖Lm v‖ := by
      intro w hw g
      rw [← (hW w v.1 v.2).2]
      calc ‖(archVectorDerivWord A w v.1) g‖ ≤ ‖archVectorDerivWord A w v.1‖ := (archVectorDerivWord A w v.1).norm_coe_le_norm g
        _ ≤ ‖Lm v‖ := norm_le_pi_norm (Lm v) ⟨w, hfin.mem_toFinset.2 hw⟩
    exact (hC v.1 v.2 _ h1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  let τ' : 𝒱 →ₗ[ℂ] ℂ := τ.comp 𝒱.subtype
  have hker : LinearMap.ker Lm ≤ LinearMap.ker τ' := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := hbd v
    rw [hv, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let g₀ : LinearMap.range Lm →ₗ[ℂ] ℂ := ((LinearMap.ker Lm).liftQ τ' hker).comp Lm.quotKerEquivRange.symm.toLinearMap
  have hg₀ : ∀ v : 𝒱, g₀ ⟨Lm v, LinearMap.mem_range_self Lm v⟩ = τ v.1 := by
    intro v
    show ((LinearMap.ker Lm).liftQ τ' hker) (Lm.quotKerEquivRange.symm ⟨Lm v, _⟩) = _
    have : Lm.quotKerEquivRange.symm ⟨Lm v, LinearMap.mem_range_self Lm v⟩ = (LinearMap.ker Lm).mkQ v := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this]; rfl
  let g₁ : LinearMap.range Lm →L[ℂ] ℂ := g₀.mkContinuous |C| (by
    rintro ⟨y, v, rfl⟩
    rw [hg₀ v]
    exact hbd v)
  obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq (LinearMap.range Lm) g₁
  refine ⟨S, Λ, fun v hv => ?_⟩
  have := hΛ ⟨Lm ⟨v, hv⟩, LinearMap.mem_range_self Lm _⟩
  rw [show g₁ ⟨Lm ⟨v, hv⟩, LinearMap.mem_range_self Lm _⟩ = τ v from hg₀ ⟨v, hv⟩] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.SmoothVectorHahnBanach
