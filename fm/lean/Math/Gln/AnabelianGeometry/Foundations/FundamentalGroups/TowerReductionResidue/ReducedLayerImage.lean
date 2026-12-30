import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ReducedPlaceSet
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.UnramifiedTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem fieldRange_le_twT_of_unramified (hUnr : TrivialInertiaIffUnramified) {k K L A : Type} [Field k] [Field K] [Field L]
    [Algebra k L] [Algebra K L] [Field A] [Algebra L A] (hK : IsAlgClosed K)
    (hLf : IsFunField K L) (l : ℕ) (hl : l.Prime) (hlK : (l : K) ≠ 0)
    (hKk : ∀ b : K, ∃ c : k, algebraMap K L b = algebraMap k L c)
    (X : Set (HPlace k L)) (S0 : Set (HPlace K L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S0, V.1 = U) → (∃ V ∈ X, V.1 = U))
    (Fb' : Type) [Field Fb'] [Algebra L Fb'] [Algebra K Fb'] [IsScalarTower K L Fb']
    [FiniteDimensional L Fb'] [IsGalois L Fb'] (hdeg : ∃ a : ℕ, Module.finrank L Fb' = l ^ a)
    (hu : IsUnramifiedOffPlaces S0 Fb') (φ : Fb' →ₐ[L] A) : φ.fieldRange ≤ twT k L A l X := by
  let e : Fb' ≃ₐ[L] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hfin : FiniteDimensional L φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hgal : IsGalois L φ.fieldRange := IsGalois.of_algEquiv e
  have hdeg' : ∃ a : ℕ, Module.finrank L φ.fieldRange = l ^ a := by
    obtain ⟨a, ha⟩ := hdeg
    exact ⟨a, (e.toLinearEquiv.finrank_eq).symm.trans ha⟩
  let _ : Algebra K A := ((algebraMap L A).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hu' : IsUnramifiedOffPlaces S0 φ.fieldRange := by
    refine isUnramifiedOffPlaces_of_equiv S0 e.toRingEquiv (fun a => e.commutes a) (fun c => ?_) hu
    apply Subtype.ext
    show φ (algebraMap K Fb' c) = algebraMap K A c
    rw [IsScalarTower.algebraMap_apply K L Fb', φ.commutes]
    rfl
  have hw : twUnramOff K L A S0 φ.fieldRange :=
    (hUnr K L A l hK hLf hl hlK S0 φ.fieldRange hfin hgal hdeg').2 hu'
  have hw' : twUnramOff k L A X φ.fieldRange := twUnramOff_of_places_subset hKk X S0 hS _ hw
  unfold twT
  exact le_iSup_of_le ⟨φ.fieldRange, hfin, hgal, hdeg', hw'⟩ le_rfl

end G
end PadicSections
