import Mathlib
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G
namespace Fin0

open NrLE

def GradedTorsionFree (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] : Prop :=
  ∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm D j, ∀ N : ℕ, N ≠ 0 → y ^ N ∈ ClosedLowerCentralTerm D (j + 1) → y ∈ ClosedLowerCentralTerm D (j + 1)

def FgSc {D H : Type} [Group D] [Group H] {I : Type} (x : I → D) (al : H →* MulAut D) (h : H)
    (q : ℕ) : Prop :=
  2 ≤ q ∧ ∀ i, ∃ g : D, al h (x i) = g * x i ^ q * g⁻¹

end Fin0

open NrLE

def DeviationFiltrationRigid : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (I : Type) (x : I → D), Gen x → Fin0.GradedTorsionFree D →
  ∀ (H : Type) [Group H] (al : H →* MulAut D), (∀ h, Continuous (al h)) →
  ∀ (h : H) (q : ℕ), Fin0.FgSc x al h q →
    (∀ (j : ℕ) (f : D), dev al h f ∈ ClosedLowerCentralTerm D j → f ∈ ClosedLowerCentralTerm D j) ∧
    (Sep D → ∀ f : D, al h f = f → f = 1)

def CocycleWeightSplitting : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (I : Type) (x : I → D), Gen x → Sep D → Fin0.GradedTorsionFree D →
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (al : H →* MulAut D), Continuous (fun p : H × D => al p.1 p.2) →
  ∀ c : H → D, IsCocycle al c → Continuous c →
  ∀ L : Set H, L.Nonempty → (∀ h ∈ L, (∃ q, Fin0.FgSc x al h q) ∧ Contact al c h) →
    closure {g : H | ∃ h ∈ L, ∃ τ : H, ∃ n : ℤ, g = τ * h ^ n * τ⁻¹} = Set.univ →
  ∃ f : D, ∀ g, tw al c f g = 1

def CocycleTrivial : Prop :=
  ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    (I : Type) (x : I → D), Gen x → Sep D → Fin0.GradedTorsionFree D →
  ∀ (H : Type) [Group H] (al : H →* MulAut D), (∀ h, Continuous (al h)) →
  ∀ c : H → D, IsCocycle al c →
  ∀ N : Subgroup H, N.Normal → (∀ n ∈ N, c n = 1) →
  ∀ h0 ∈ N, ∀ q, Fin0.FgSc x al h0 q → ∀ g, c g = 1

end G
end PadicSections
