import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceEquivariance.ConjugateReduction

open Classical

namespace PadicSections.G.Mv

open PadicSections.G PadicSections.G.ThetaVarieties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem adeleCorrespondence_of_galois_conj (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) (hAc : PlaceDivisorThirdStatement) (hJR : CurveWithFormFifthStatement) (hJ8 : J8) {p : ℕ}
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω}
    (hC' : C'.IsCurveModel) (Δ' : CoordinateDerivation₂ C') {P : C'.CurvePlace₂} {X : C.Dv} (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ k0 K k Ω, σ c = c) {ξ : C.CurvePlace₂ →₀ C.F} {ζ : C'.CurvePlace₂ →₀ C'.F} (hξ : IsRationalRepartition k C ξ)
    (hP : PhR k p Δ Δ' (C'.gp σ P) (C.gs σ X) ξ ζ) : PhR k p Δ Δ' P X ξ ζ := by
  refine ⟨hP.1, hP.2.1, fun s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hD hsupp => ?_⟩
  have hs' := conjSpecialization_ov s σ hσ hs
  obtain ⟨u₁, rd₁, rp₁, hR₁⟩ := hJR p K k Ω hp hU C hC _ hs'
  obtain ⟨u₂, rd₂, rp₂, hR₂⟩ := hJR p K k Ω hp hU C' hC' _ hs'
  have key := hP.2.2 _ u₁ rd₁ rp₁ u₂ rd₂ rp₂ hs' hR₁ hR₂ ((C.lift σ).σ f) (C.gs σ Df) (C.gs σ Y')
    (by simpa using hf) (isDivOf_push_semilinearAut _ hD) (by
      intro x hx hmem
      simp only [Cv.gs] at hx
      rw [← map_add, ← map_nsmul, ← map_sub, support_push_semilinearAut] at hx
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hx
      have e : B.HPlace.push (C.lift σ) x₀ = C.gp σ x₀ := rfl
      rw [e, conjReduction_galoisConj_place hJ8 hp hU hC σ hσ hs hR hR₁] at hmem
      exact hsupp x₀ hx₀ hmem)
  rw [conjReduction_galoisConj_place hJ8 hp hU hC' σ hσ hs hR' hR₂ P] at key
  have hdl : Δ.dl ((C.lift σ).σ f) = (C.lift σ).σ (Δ.dl f) := by
    rw [CoordinateDerivation₂.dl, CoordinateDerivation₂.dl, derivation_lift_comm₂ hDe2 hp hU hC Δ σ, map_div₀]
  rw [hdl, adelePairing_galois_equivariant hDe2 hCa0 hAc hp hU hC Δ σ ξ hξ hσ, value_galoisConj_place hC' σ hσ P (hP.1 _),
    ← map_sub] at key
  have := (mem_conjSpecialization_iff s σ _).1 key
  simpa using this

end PadicSections.G.Mv
