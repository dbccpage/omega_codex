import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.ConjugateDivisors
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.ImageStabilization

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cartierTensor_tmul (hTn2 : TensorDifferentialAuxiliaryA) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C₁ C₂ : Cv K Ω) (hC₁ : C₁.IsCurveModel)
    (hC₂ : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (x : C₁.F) (x' : C₂.F) :
    C2 p Δ₁ Δ₂ (x ⊗ₜ[Ω] x') = Δ₁.CartierOperator p x ⊗ₜ[Ω] Δ₂.CartierOperator p x' := by
  have hh := (hTn2 p K k Ω hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂).1.exists
  unfold C2
  rw [dif_pos hh]
  exact Classical.choose_spec hh x x'

theorem cartierTensor_iterate_tmul (hTn2 : TensorDifferentialAuxiliaryA) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C₁ C₂ : Cv K Ω) (hC₁ : C₁.IsCurveModel)
    (hC₂ : C₂.IsCurveModel) (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (e : ℕ) : ∀ (x : C₁.F) (x' : C₂.F),
    (C2 p Δ₁ Δ₂)^[e] (x ⊗ₜ[Ω] x') = (Δ₁.CartierOperator p)^[e] x ⊗ₜ[Ω] (Δ₂.CartierOperator p)^[e] x' := by
  induction e with
  | zero => intro x x'; rfl
  | succ e ih =>
    intro x x'
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      cartierTensor_tmul hTn2 hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂, ih]

theorem zero_mem_stableForms (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) : (0 : C.F) ∈ StableCartierImage p Δ D :=
  fun e => ⟨0, zero_mem _, cartier_iterate_zero hCa0 hp hU C hC Δ e⟩

theorem exists_ne_zero_mem_stableForms (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (D : C.Dv) (hSt : StableCartierImage p Δ D ≠ {0}) : ∃ x ∈ StableCartierImage p Δ D, x ≠ 0 := by
  by_contra hh
  apply hSt
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hx0
    exact hh ⟨x, hx, hx0⟩
  · rintro rfl
    exact zero_mem_stableForms hCa0 hp hU C hC Δ D

end S

theorem twoFormNotNilpotent_of_parts (hTn2 : TensorDifferentialAuxiliaryA) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc)
    (hKtf : Ktf) (hKtg : Ktg) : TwoFormNotNilpotent := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC hNH Δ π hπ a D ha hKc hSt hNl
  obtain ⟨x₀, hx₀, hx₀ne⟩ := exists_ne_zero_mem_stableForms hCa0 hp hU C hC.1 Δ D hSt
  have hKn : HasThetaPullbackDatum C T π (-a) (-D) := thetaPullback_neg hKta hKtb hKtc hKtf hp hU C hC.1 hT hπ hKc
  have hgn := generic_point_neg hT ha
  obtain ⟨σ, hσ, f, hf, hfD⟩ := exists_algEquiv_isDivOf_conj_sub_of_kc hKtb hKtc hKtf hKtg hp hU C hC.1 hT hπ ha hgn hKc hKn
  have hl := lift_mem_cartierStable hDe2 hCa0 hp hU C hC Δ σ hσ D x₀ hx₀
  have hx₁ := mul_mem_cartierStable_sub hCa0 hp hU C hC.1 Δ f _ _ hfD _ hl
  rw [sub_sub_cancel] at hx₁
  have hx₁ne : f * (C.lift σ).σ x₀ ≠ 0 := mul_ne_zero hf ((map_ne_zero _).2 hx₀ne)
  obtain ⟨e, he⟩ := hNl
  obtain ⟨y, hy, hye⟩ := hx₀ e
  obtain ⟨y', hy', hye'⟩ := hx₁ e
  have hmem : y ⊗ₜ[Ω] y' ∈ TensorDifferentials Δ Δ (p ^ e • (D, -D)) :=
    Submodule.subset_span ⟨y, by simpa using hy, y', by simpa using hy', rfl⟩
  have h0 := he _ hmem
  rw [cartierTensor_iterate_tmul hTn2 hp hU C C hC.1 hC.1 Δ Δ e, hye, hye'] at h0
  have h1 := congrArg (LinearMap.mul' Ω C.F) h0
  rw [LinearMap.mul'_apply, map_zero] at h1
  exact mul_ne_zero hx₀ne hx₁ne h1

end PadicSections.G.Mv
