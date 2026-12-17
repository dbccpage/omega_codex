import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.0.1.ReentryScopeFuel»

/-!
# PFP 002 — SignedPresentations
Source: `ANA-050-PFP/002_pfp_signed_presentations_and_search_frontier/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 5a0105d578902a740cdb8724d5720c35157e7fbb
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Sections 2–5: parity, honest search boundary and witnessed signed-pair cancellation. Existing finite obstruction results remain canonical; the walk proof assumes the gauge equation only on declared links.

Retained obligations / evidence (not implied by the Lean fragment):
PFP002-01 closed-walk equivalence for symmetric links proved using classical choice; finite spanning-forest certificate construction remains open; thermal exponential PFP002-03 and analytic convergence PFP002-12 are external. PFP002-09 exact 64-state Fock enumeration and rational exponential enclosures remain in exact_fock_gap.py and manuscript §6; a signed Int pairing theorem is NOT that analytic claim. PFP002-04–07,10–11 retain original search/replay tests, no runtime replay claimed.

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
  | nil => cases g u <;> rfl
  | @extend v w p bit prior he ih =>
    rw [ih,hg v w bit he]
    cases g u <;> cases g v <;> cases g w <;> rfl

theorem all_closed_even {V : Type} {Link : V → V → Bool → Prop}
    (g : V → Bool) (hg : ∀ u v bit, Link u v bit → bit = (g u != g v))
    (v : V) (p : Bool) (h : Walk Link v v p) : p = false := by
  have hq := walk_gauge g hg h
  cases g v <;> simp_all

/-- Walk followed by another walk traversed backwards. -/
theorem join_reverse {V : Type} {L : V → V → Bool → Prop}
    (sym : ∀ a b t, L a b t → L b a t)
    {x y z : V} {p q : Bool} (h : Walk L x z p) (k : Walk L y z q) :
    Walk L x y (p != q) := by
  induction k generalizing p with
  | nil => simpa using h
  | @extend v w r t _ e ih =>
    have h' := ih (Walk.extend h (sym v w t e))
    have eq : ((p != t) != r) = (p != (r != t)) := by
      cases p <;> cases r <;> cases t <;> rfl
    rw [eq] at h'
    exact h'

/-- PFP002-01. Choose a root from the predicate of vertices reaching each
endpoint. Adjacent endpoints have equal predicates and therefore share a
root. This existence proof uses classical choice, without a search order. -/
theorem gauge_iff_even {V : Type} (L : V → V → Bool → Prop)
    (sym : ∀ a b t, L a b t → L b a t) :
    (∃ g : V → Bool, ∀ u v t, L u v t → t = (g u != g v)) ↔
      ∀ v p, Walk L v v p → p = false := by
  constructor
  · rintro ⟨g,h⟩
    exact all_closed_even g h
  intro even
  let reach := fun v x => ∃ p, Walk L x v p
  have inhabited : ∀ v, ∃ x, reach v x := fun v => ⟨v,false,.nil v⟩
  let root := fun v => Classical.choose (inhabited v)
  have same : ∀ u v t, L u v t → root u = root v := by
    intro u v t e
    have eq : reach u = reach v := by
      funext x
      apply propext
      constructor
      · rintro ⟨p,h⟩
        exact ⟨_,.extend h e⟩
      · rintro ⟨p,h⟩
        exact ⟨_,.extend h (sym u v t e)⟩
    unfold root
    exact congrArg (fun s : {f : V → Prop // ∃ x, f x} => Classical.choose s.property)
      (Subtype.ext eq : (⟨reach u,inhabited u⟩ : {f : V → Prop // ∃ x, f x}) =
        ⟨reach v,inhabited v⟩)
  have paths : ∀ v, ∃ p, Walk L (root v) v p :=
    fun v => Classical.choose_spec (inhabited v)
  let g := fun v => Classical.choose (paths v)
  have pg : ∀ v, Walk L (root v) v (g v) := fun v => Classical.choose_spec (paths v)
  refine ⟨g,?_⟩
  intro u v bit e
  have pv := pg v
  rw [← same u v bit e] at pv
  have par := even _ _ (join_reverse sym (.extend (pg u) e) pv)
  cases hu : g u <;> cases hv : g v <;> cases bit <;> simp [hu,hv] at par ⊢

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
