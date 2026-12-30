import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.Statements

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroUniqueness

open B

def UniqueOfBothConstant : Prop :=
  GaloisLiftsToTower₂ → CompatibleLiftUnique → StabilizerPlacesCorrespond →
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (a a' : Fin n → Option (HE.Cl K)) (al : HR.MarkedLineGaloisGroup l a ≃ₜ* π.ker)
    (al' : HR.MarkedLineGaloisGroup l a' ≃ₜ* π.ker), IsGenusZeroSolution π c l a al → IsGenusZeroSolution π c l a' al' →
  (∀ (j : Fin n) (aj : HE.Cl K), a j = some aj → aj ∈ HR.kF (K := K) p) →
  (∀ (j : Fin n) (aj : HE.Cl K), a' j = some aj → aj ∈ HR.kF (K := K) p) →
    ∃ e : ℕ, (∀ i, a' i = Option.map (fun x => x ^ (p ^ e)) (a i)) ∨
      (∀ i, a i = Option.map (fun x => x ^ (p ^ e)) (a' i))

theorem genusZeroPointsUnique_of_bothConstant (h1a : GaloisLiftsToTower₂) (h1b : CompatibleLiftUnique) (h1d : StabilizerPlacesCorrespond) (h2 : KummerCharactersPowerRelation) (h3 : CrossRatioKummerRelation)
    (h4 : DivisorsCongruentModPowers) (h5a : UniqueOfNonconstantPoint) (h5c : UniqueOfBothConstant) : GenusZeroPointsUnique := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ π c a a' al al' hs hs'
  by_cases hc : ∃ (j : Fin n) (aj : HE.Cl K), a j = some aj ∧ aj ∉ HR.kF (K := K) p
  · exact h5a h2 h3 h4 p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' hc
  · by_cases hc' : ∃ (j : Fin n) (aj : HE.Cl K), a' j = some aj ∧ aj ∉ HR.kF (K := K) p
    · obtain ⟨e, he⟩ := h5a h2 h3 h4 p l n hp hl hpl hn ka K hK E π c a' a al' al hs' hs hc'
      exact ⟨e, he.symm⟩
    · push Not at hc hc'
      exact h5c h1a h1b h1d p l n hp hl hpl hn ka K hK E π c a a' al al' hs hs' hc hc'

end GenusZeroUniqueness
end G
end PadicSections
