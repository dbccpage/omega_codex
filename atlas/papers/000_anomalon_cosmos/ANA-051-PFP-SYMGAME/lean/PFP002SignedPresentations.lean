import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.0.1.ReentryScopeFuel»

/-!
# PFP 002 — SignedPresentations
Source: `ANA-050-PFP/002_pfp_signed_presentations_and_search_frontier/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 5a0105d578902a740cdb8724d5720c35157e7fbb
AuthorityEffect: None. Review candidate; compilation NOT_RUN for this revision.

Sections 2–5: parity, honest search boundary and witnessed signed-pair cancellation. Existing finite obstruction results remain canonical; the path lemma assumes a gauge equation for all supplied pairs (restrict to valid walks before transferring to a graph).

Retained obligations / evidence (not implied by the Lean fragment):
PFP002-01 general closed-walk necessity and sufficiency under supplied rooted path/cycle certificate formalized here; finite spanning-forest certificate construction remains open; thermal exponential PFP002-03 and analytic convergence PFP002-12 are external. PFP002-09 exact 64-state Fock enumeration and rational exponential enclosures remain in exact_fock_gap.py and manuscript §6; a signed Int pairing theorem is NOT that analytic claim. PFP002-04–07,10–11 retain original search/replay tests, no runtime replay claimed.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.tri_gauge_even_parity
#check Aleph.Discovery.Pfp.tri_all_ones_no_gauge
#check Aleph.Discovery.Pfp.self_loop_no_gauge
#check Aleph.Discovery.Pfp.path_gauge_solves
#check Aleph.Discovery.Pfp.stoquastic_sign_flip
#check Aleph.Discovery.Pfp.pairSum_zero
#check Aleph.Discovery.Pfp.nonnegative_not_pairable
#check Aleph.Discovery.Pfp.enumeration_budget_trace
#check Aleph.Discovery.Pfp.certificate_isPhi

namespace PFPReview.F002

/-- Edge-labelled walks support parallel edges through the ternary Link
relation, including loops. The bit is accumulated by XOR. -/
inductive Walk {V : Type} (Link : V → V → Bool → Prop) :
    V → V → Bool → Prop where
  | nil (v : V) : Walk Link v v false
  | extend {u v w : V} {p bit : Bool}
      (prior : Walk Link u v p) (edge : Link v w bit) :
      Walk Link u w (p != bit)

theorem walk_gauge {V : Type} {Link : V → V → Bool → Prop}
    (g : V → Bool) (hg : ∀ u v bit, Link u v bit → bit = (g u != g v))
    {u v : V} {p : Bool} (h : Walk Link u v p) :
    p = (g u != g v) := by
  induction h with
  | nil v => cases g v <;> rfl
  | @extend u v w p bit prior he ih =>
    rw [ih,hg v w bit he]
    cases g u <;> cases g v <;> cases g w <;> rfl

theorem all_closed_even {V : Type} {Link : V → V → Bool → Prop}
    (g : V → Bool) (hg : ∀ u v bit, Link u v bit → bit = (g u != g v))
    (v : V) (p : Bool) (h : Walk Link v v p) : p = false := by
  have hq := walk_gauge g hg h
  cases g v <;> simp_all

/-- Sufficient rooted certificate: select one component root and witnessed
path parity per vertex, and a closed walk through each edge formed by the
two rooted paths. The graph traversal constructs these supplied witnesses.
This statement handles parallel edges independently. -/
structure RootedCertificate {V : Type} (Link : V → V → Bool → Prop) where
  root : V → V
  label : V → Bool
  path : ∀ v, Walk Link (root v) v (label v)
  edgeCycle : ∀ u v bit, Link u v bit →
    Walk Link (root u) (root u) ((label u != bit) != label v)

theorem rooted_certificate_gauges {V : Type} {Link : V → V → Bool → Prop}
    (cert : RootedCertificate Link)
    (even : ∀ v p, Walk Link v v p → p = false) :
    ∀ u v bit, Link u v bit → bit = (cert.label u != cert.label v) := by
  intro u v bit h
  have he := even _ _ (cert.edgeCycle u v bit h)
  cases hu : cert.label u <;> cases hv : cert.label v <;> cases bit <;>
    simp_all

/-- Section 4. Coverage is the checked prefix, not the fact that a search
ended. The exact suffix starts at the first untested index. -/
def Exhausted (accepts : Nat → Bool) (total tested : Nat) : Prop :=
  tested = total ∧ ∀ i, i < tested → accepts i = false

theorem unknown_not_exhausted (accepts : Nat → Bool) {tested total : Nat}
    (h : tested < total) : ¬ Exhausted accepts total tested := by
  intro he
  have heq := he.1
  omega

theorem exhausted_no_candidate (accepts : Nat → Bool) {tested total : Nat}
    (h : Exhausted accepts total tested) :
    ∀ i, i < total → accepts i = false := by
  intro i hi
  have ht := h.1
  exact h.2 i (by omega)

/-- Section 5. Signed weight is Int after one common scaling.
A valid partner reverses the entire signed contribution. -/
def PairCertificate {X : Type} (I : X → X) (w : X → Int) : Prop :=
  (∀ x, I (I x) = x) ∧ (∀ x, I x ≠ x) ∧ (∀ x, w (I x) = -w x)

theorem paired_contribution_zero {X : Type} {I : X → X} {w : X → Int}
    (h : PairCertificate I w) (x : X) : w x + w (I x) = 0 := by
  rw [h.2.2 x]
  omega

theorem isolated_negative_no_pair {X : Type} {w : X → Int} (x : X)
    (h : ∀ y, w y ≠ -w x) : ¬ ∃ I, PairCertificate I w := by
  rintro ⟨I, hI⟩
  exact h (I x) (hI.2.2 x)

end PFPReview.F002
