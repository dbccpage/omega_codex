import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def TrivialInertiaIffUnramified : Prop :=
  ∀ (K F AA : Type) [Field K] [Field F] [Algebra K F] [Field AA] [Algebra F AA] [Algebra K AA]
    [IsScalarTower K F AA] (l : ℕ), IsAlgClosed K → IsFunField K F → l.Prime → (l : K) ≠ 0 →
    ∀ (S : Set (HPlace K F)) (E : IntermediateField F AA), FiniteDimensional F E →
      IsGalois F E → (∃ a : ℕ, Module.finrank F E = l ^ a) →
      (twUnramOff K F AA S E ↔ IsUnramifiedOffPlaces S E)

def TowerLayersDirected : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twBase k L A l → ∀ (S : Set (HPlace k L)) (s : Finset A), (∀ x ∈ s, x ∈ twT k L A l S) →
      ∃ E : IntermediateField L A, FiniteDimensional L E ∧ IsGalois L E ∧
        (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E ∧ ∀ x ∈ s, x ∈ E

end G
end PadicSections
