/-!
# Empty expression

This file defines the boundary that an empty expression type carries no report.

AuthorityEffect: None.

Terms: both results hold on `Empty`. No further terms.

DAG section: `aleph:sec_3A`.

Restates `fm/lean/AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean` lines
1611-1614 (`no_report_in_empty_expr`).
-/

namespace Aleph.ANA001.EmptyReport

theorem no_report_in_empty_expr : ¬ ∃ (_rep : Unit → Empty), True := by
  rintro ⟨rep, _⟩
  exact nomatch (rep ())

theorem empty_list_holds_no_report : ¬ ∃ r : Empty, r ∈ ([] : List Empty) := by
  intro ⟨r, _⟩
  exact nomatch r

end Aleph.ANA001.EmptyReport
