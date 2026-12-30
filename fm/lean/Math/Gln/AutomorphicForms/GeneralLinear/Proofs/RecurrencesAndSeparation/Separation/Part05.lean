import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationFifthPart
open GeneralLinearForms.RecurrencesAndSeparation

theorem main : MultisetEqOfEscapingBounds := by
  intro E A O J hJ hle hcard hfin
  have hB : (⋃ z ∈ E.toFinset, {j | z ∈ O j}).Finite :=
    Set.Finite.biUnion E.toFinset.finite_toSet fun z _ => hfin z
  obtain ⟨j, hj, hjB⟩ := (hJ.diff hB).nonempty
  have hEA : E ≤ A := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ E
    · have h0 : z ∉ O j := fun h => hjB (Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hz)) h)
      have := Multiset.le_iff_count.1 (hle j hj) z
      rwa [Multiset.count_add, Multiset.count_eq_zero_of_notMem h0, add_zero] at this
    · rw [Multiset.count_eq_zero_of_notMem hz]; exact Nat.zero_le _
  exact Multiset.eq_of_le_of_card_le hEA hcard.ge

end GeneralLinearForms.Proofs₂.SeparationFifthPart
