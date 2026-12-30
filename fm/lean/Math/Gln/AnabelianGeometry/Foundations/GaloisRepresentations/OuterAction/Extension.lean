import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.DescentToRationals
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OuterAction.OuterAutomorphisms
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineOuterAction

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0

def OuterActionExtension : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (F A O : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
    (ev : A →* MulAut F) (pr : A →* O), IsCenterlessOuterQuotient ev pr →
  ∀ ρ : HE.GK K →* O, Continuous ρ →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E) (_ : TotallyDisconnectedSpace E)
      (π : E →* HE.GK K) (j : F ≃ₜ* π.ker) (q : E →* A), Continuous π ∧ Continuous q ∧
      (∀ e, pr (q e) = ρ (π e) ∧ ∀ f, (j (ev (q e) f) : E) = e * j f * e⁻¹) ∧
      ∀ (g : HE.GK K) (α : A), pr α = ρ g → ∃! e, π e = g ∧ q e = α

def OuterGeometricOfGeometric : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ (S : Set (ValuationSubring K)) (X : Set (HE.Cl K)), Geo l K S X → GeO l K S X

def OuterGeometricOfExtension : Prop := OuterActionExtension → OuterGeometricOfGeometric
def OuterGeometricAllBasesReduction : Prop := OuterGeometricOfGeometric → GeometricOverRationals → GeometricOverNumberFields → GeometricOverImaginaryQuadratic → GeometricOverQuadraticTower → OuterGeometricAllBases

def ContinuousOuterQuotientOfPresented : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Type) [Finite ι] (R : Set (FreeGroup ι)) (F : Type) [Group F]
  [TopologicalSpace F] [IsTopologicalGroup F] (x : ι → F), IsPresented l F x R →
  (∀ z : F, (∀ y, z * y = y * z) → z = 1) →
  ∃ (A O : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (_ : T2Space A) (_ : TotallyDisconnectedSpace A)
    (_ : Group O) (_ : TopologicalSpace O) (_ : IsTopologicalGroup O) (_ : CompactSpace O) (_ : T2Space O) (_ : TotallyDisconnectedSpace O)
    (ev : A →* MulAut F) (pr : A →* O), IsCenterlessOuterQuotient ev pr ∧ ∀ φ : MulAut F, Continuous φ → φ ∈ ev.range

def KernelIsCentrelessFreeProL : Prop := ∀ l : ℕ, l.Prime → ∀ (K : Type) [Field K] [NumberField K],
  ∀ n : ℕ, 3 ≤ n → ∀ a : Fin n → Option (HE.Cl K), PtNorm a → Fixed a →
    (∀ z : (towerPairProj l a).ker, (∀ y, z * y = y * z) → z = 1) ∧
      ∃ (m : ℕ) (x : Fin m → (towerPairProj l a).ker), IsPresented l _ x ∅

def ExtensionOfSpecialisationIsomorphism : Prop := ExistsSpecialisationIsomorphism → KernelIsCentrelessFreeProL
def PuncturedLineOuterModelReduction : Prop := ContinuousOuterQuotientOfPresented → KernelIsCentrelessFreeProL → GoodLinesAreMembers → PuncturedLineOuterModel

end PuncturedLineOuterAction
end G
end PadicSections
