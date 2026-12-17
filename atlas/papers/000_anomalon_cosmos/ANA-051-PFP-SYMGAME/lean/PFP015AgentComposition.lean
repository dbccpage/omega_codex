import Aleph.«0.4.1.13.3.Gluing»
import Aleph.«0.8.6.1.0.OperadicInterface»

/-!
# PFP 015 — AgentComposition
Source: `ANA-050-PFP/015_pfp_local_to_global_agent_composition/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 8a04c3163707ba2a1e4ce9bea5c64195eaaca5b4
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Paper 015 §§1–5: exact existence and covered uniqueness, full-cover uniqueness, permitted local rows and global correspondence via original owner. Preserve the distinction between jointly selected rows and pairwise satisfiable relations. §7 typed composition is separate from gluing.

Retained obligations / evidence (not implied by the Lean fragment):
Dependent varying/empty value domains require a covered-carrier (not inhabited total A) variant; the actual source already treats uncovered empty-domain failure. Keep local relation code and falsifiers, typed integration checks and campaign extension evidence.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.pairwise_iff_exists_glue
#check Aleph.Discovery.Pfp.glue_unique_on_covered
#check Aleph.Discovery.Pfp.glue_unique_of_cover
#check Aleph.Discovery.Pfp.global_solution_restricts
#check Aleph.Discovery.Pfp.glue_global_solution
#check Aleph.Discovery.Pfp.glue_restrictFamily
#check Aleph.Discovery.Pfp.cycle_locally_satisfiable
#check Aleph.Discovery.Pfp.cycle_globally_unsatisfiable
#check Aleph.Discovery.Pfp.cycle_family_no_glue
#check Aleph.Discovery.Pfp.equality_cycle_two_solutions
#check Aleph.Discovery.Pfp.plug_some_iff
#check Aleph.Discovery.Pfp.match_not_fidelity

namespace PFPReview.F015

open Aleph.Discovery.Pfp

/-- §2: the whole iff plus uniqueness on covered variables, expressed
using the actual canonical Patch and Glues predicates. The global total
function requires an inhabited common value carrier off the cover. -/
theorem selected_family_exact_on_cover {V A : Type} [Inhabited A]
    (family : List (Patch V A)) :
    PairwiseAgree family ↔
      ∃ g : V → A, Glues family g ∧
        ∀ h : V → A, Glues family h → ∀ v, Covered family v → g v = h v := by
  constructor
  · intro hp
    obtain ⟨g,hg⟩ := (pairwise_iff_exists_glue family).mp hp
    exact ⟨g,hg,fun h hh v hv => glue_unique_on_covered hg hh hv⟩
  · rintro ⟨g,hg,_⟩
    exact pairwise_of_glues hg

/-- §2: with full coverage, the glued assignment is unique as a total
function; local permission must still be checked on every selected row. -/
theorem selected_family_unique_total {V A : Type} [Inhabited A]
    (family : List (Patch V A)) (hp : PairwiseAgree family)
    (hcov : ∀ v, Covered family v) :
    ∃ g : V → A, Glues family g ∧ ∀ h, Glues family h → g = h := by
  obtain ⟨g,hg⟩ := (pairwise_iff_exists_glue family).mp hp
  exact ⟨g,hg,fun h hh => glue_unique_of_cover hg hh hcov⟩

end PFPReview.F015
