import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ConjugateLocalEquations

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem av_galois_equivariant (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (δ : C.F → C.F) (X : C.Dv) (g : C.CurvePlace₂ → C.F) {h : C.F}
    (hh : h ∈ C.FunctionSubfieldOver (k0 K k Ω)) :
    Δ.av δ 0 (C.gs σ X) g h = σ (Δ.av (fun f => (C.lift σ).σ.symm (δ ((C.lift σ).σ f))) 0 X
      (fun V => (C.lift σ).σ.symm (g (C.gp σ V))) h) := by
  have hrs := residue_galois_equivariant hDe2 hCa0 hAc hp hU hC Δ σ
  have hfix := lift_fixes_base_functions hC σ hσ h hh
  simp only [Cv.gp] at hrs ⊢
  unfold CoordinateDerivation₂.av
  simp only [Cv.gs]
  rw [support_push_semilinearAut, Finset.sum_image (fun a _ b _ hab => B.HPlace.push_injective _ hab), map_sum]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [← hrs]
  congr 1
  simp only [Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul, sub_zero,
    RingEquiv.apply_symm_apply, map_mul, map_div₀, hfix]

theorem isForwardDifferentialMap_galoisConj (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv} {A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0} (hA : IsForwardDifferentialMap k Δ Δ' P X A)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) :
    IsForwardDifferentialMap k Δ Δ' (C'.gp σ P) (C.gs σ X) A := by
  intro D δ g hF hLf hδ hLe h hh
  have hE : ∀ a ∈ C'.ptF (k0 K k Ω) P, σ a ∈ C'.ptF (k0 K k Ω) (C'.gp σ P) := by
    intro a ha; rw [pointField_galoisConj hC' σ hσ]; exact ⟨a, ha, rfl⟩
  have hE' : ∀ a ∈ C'.ptF (k0 K k Ω) (C'.gp σ P), σ.symm a ∈ C'.ptF (k0 K k Ω) P := by
    intro a ha; rw [pointField_galoisConj hC' σ hσ] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    simpa using hb
  have hδ1 : (fun f => (C.lift σ).σ.symm (δ ((C.lift σ).σ f))) Δ.t₀ = 0 := by
    simp only [GaloisActionLift.lift_F0 C hC σ Δ.h₀, hδ, map_zero]
  obtain ⟨hm, hval⟩ := hA _ _ _ (isDerivationOnValuesAt_of_galoisConj hDe2 hp hU hC' Δ' σ hσ hF)
    (lf_galois_conj hC σ hE hE' hLf) hδ1 (localEquations_of_galoisConj hC σ hE' hLe) h hh
  refine ⟨hm, ?_⟩
  rw [value_galoisConj_place hC' σ hσ P hm, hval, av_galois_equivariant hDe2 hCa0 hAc hp hU hC Δ σ hσ δ X g hh]

theorem isBackwardDifferentialMap_galoisConj (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) {p : ℕ}
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv} {Bm : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0}
    (hB : IsBackwardDifferentialMap k p Δ Δ' P X Bm) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) :
    IsBackwardDifferentialMap k p Δ Δ' (C'.gp σ P) (C.gs σ X) Bm := fun ξ ζ hξ hP η =>
  hB ξ ζ hξ (adeleCorrespondence_of_galois_conj hDe2 hCa0 hAc hJR hJ8 hp hU hC Δ hC' Δ' σ hσ hξ hP) η

theorem galoisEquivariance_of_premises (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) :
    GaloisEquivariance := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X A Bm hX hA hB σ hσ
  exact ⟨isForwardDifferentialMap_galoisConj hDe2 hCa0 hAc hp hU hC Δ hC' Δ' hA σ hσ,
    isBackwardDifferentialMap_galoisConj hDe2 hCa0 hAc hJR hJ8 hp hU hC Δ hC' Δ' hB σ hσ⟩

end PadicSections.G.Mv
