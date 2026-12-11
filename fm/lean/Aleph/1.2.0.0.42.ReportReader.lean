import Aleph.«1.2.0.0.39.ReaderCorpusReuse»

/-!
# Aleph.«1.2.0.0.42.ReportReader»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/ReportReader.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.42.ReportReader` is a filing address.
-/


set_option autoImplicit false

namespace OmegaCodex.Cosmos.ReaderCorpusReuse

open OmegaCodex.Cosmos.EncounterPerformance

universe u v w

/-- A report can carry a party's verdict exactly when all histories with that
report agree on acceptance. The constructed reader states a proposition about
realized histories. Running it would require a procedure available to the party. -/
theorem reader_factors_iff {H : Type u} {V : Type v} {W : Type w}
    (view : H → V) (read : V → Prop) (report : H → W) :
    (∃ readReport : W → Prop, ∀ k, read (view k) ↔ readReport (report k)) ↔
      ∀ i j, report i = report j → (read (view i) ↔ read (view j)) := by
  constructor
  · rintro ⟨readReport, agree⟩ i j same
    exact (agree i).trans (same ▸ (agree j).symm)
  · intro consistent
    refine ⟨fun w => ∃ i, report i = w ∧ read (view i), fun j => ?_⟩
    exact ⟨fun yes => ⟨j, rfl, yes⟩,
      fun ⟨i, same, yes⟩ => (consistent i j same).mp yes⟩

/-- Across all claims and histories, a reader of a reduced report exists
exactly when the original verdict is constant on each realized report fiber. -/
theorem report_warrants_iff {H : Type u} {V : Type v} {W : Type w}
    (view : H → V) (read : V → Prop) (report : H → W) :
    (∃ readReport : W → Prop, ∀ (claim : H → Prop) (here : H),
      ReaderWarrantsAt view read claim here ↔ ReaderWarrantsAt report readReport claim here) ↔
      ∀ i j, report i = report j → (read (view i) ↔ read (view j)) := by
  rw [← reader_factors_iff view read report]
  exact exists_congr (fun readReport => all_warrants_iff_readers_agree view read report readReport)

end OmegaCodex.Cosmos.ReaderCorpusReuse
