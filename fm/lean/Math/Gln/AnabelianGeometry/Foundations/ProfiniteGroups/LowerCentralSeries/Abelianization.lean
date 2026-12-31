import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G
namespace NrLE

def IsDualCharacterFamily₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type} [DecidableEq ι]
    (l : ℕ) [Fact l.Prime] (x : ι → G) (ch : ι → G →* Multiplicative ℤ_[l]) : Prop :=
  (∀ i, Continuous (ch i)) ∧
  (∀ i m, ch i (x m) = if i = m then Multiplicative.ofAdd 1 else 1) ∧
  ∀ y : G, y ∈ ClosedLowerCentralTerm G 2 ↔ ∀ i, ch i y = 1

def PadicCharactersFirstFiltrationStep : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (ι : Type) [Finite ι] [DecidableEq ι] (x : ι → G) (i0 : ι)
    (ch : ι → G →* Multiplicative ℤ_[l]), IsDualCharacterFamily₂ l x ch → (∃ i, i ≠ i0) →
    (∀ y : G, y ≠ 1 → ∃ V : OpenNormalSubgroup G, y ∉ (V : Subgroup G)) →
    ((∀ i (V : OpenNormalSubgroup G), ∃ k : ℕ, x i ^ (l ^ k) ∈ (V : Subgroup G)) → AbelianizationIndependence x) ∧
    (∀ (de : G ≃ₜ* G) (f : ι → G), ConjugatorsAgreeModCentralTerm x i0 1 de f →
      (∀ i m m', m ≠ i → m' ≠ i → ch i (f m) = ch i (f m')) → ExistsConjugatorAtDepth x i0 2 de) ∧
    (Ce x → ∀ (de de' : G ≃ₜ* G) (w : G) (f f' : ι → G), (∀ y, de' y = w * de y * w⁻¹) →
      ConjugatorsAgreeModCentralTerm x i0 1 de f → ConjugatorsAgreeModCentralTerm x i0 1 de' f' →
      ∀ i m m', m ≠ i → m' ≠ i → ch i (f' m * (f' m')⁻¹) = ch i (f m * (f m')⁻¹))

end NrLE
end G
end PadicSections
