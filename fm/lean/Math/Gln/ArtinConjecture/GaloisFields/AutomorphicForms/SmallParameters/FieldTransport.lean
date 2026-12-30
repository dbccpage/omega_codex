import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallParameters.ModelIndependence
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.FieldIsomorphismTransport
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.SmallParameterTransport
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct

theorem fld_model (k : Type) [Field k] [NumberField k] : ∃ (k' : CharactersWithLocalConditions.Fld) (_ : NumberField k'), Nonempty (k' ≃+* k) := by
  obtain ⟨f, -, σ, -⟩ := RamanujanSelberg.AlgebraicClosureModel.ex_model k
  have : FiniteDimensional ℚ f := LinearEquiv.finiteDimensional σ.toRatAlgEquiv.toLinearEquiv
  exact ⟨f, { to_charZero := inferInstance, to_finiteDimensional := inferInstance }, ⟨σ.symm⟩⟩

def trF {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}
    (π : Cusp L (Fin n)) : Cusp K (Fin n) := ⟨_, isCusp_map_adelicTransport σ π.2⟩

theorem tr_conj {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}
    (π : Cusp L (Fin n)) : IsConj σ (trF σ π) π := (isConj_iff σ).2 rfl

theorem unit_conj {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}
    {π : Cusp L (Fin n)} (h : π.Unitary) : (trF σ π).Unitary :=
  h.imp fun s h => ⟨h.1, fun φ hφ t g => by
    rw [show (trF σ π).1 = Submodule.map (LinearMap.funLeft ℂ ℂ (cjG σ)) π.1 from
      (isConj_iff σ).1 (tr_conj σ π)] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, h.2 ψ hψ]⟩

end ArtinGaloisProofs.SmallParameterTransport
