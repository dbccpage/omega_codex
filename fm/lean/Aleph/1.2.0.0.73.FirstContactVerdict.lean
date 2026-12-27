import Aleph.«0.2.3.0.0.ObserverBridge»

/-!
# Aleph.«1.2.0.0.73.FirstContactVerdict»

Absorbed from `atlas/ANA-006-COGOPS/004_carrier_relative_first_contact/lean/FirstContactVerdict.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.73.FirstContactVerdict` is a filing address.
Import adjustment (only change from the source besides this header):
`import WTFATA` and `import ReportFiberDescent` are dropped — neither is
used by any proof in this file (ReportFiberDescent is named only in
comments, as the owner of the finite lost-bit obstruction) — and
`import ObserverBridge` becomes the canonical Aleph owner module above.
-/

/-
FirstContactVerdict.lean — the both-sides verdict for ANA-006-COGOPS/004,
in kernel-checked form.  Added 2026-12-25 (see
carrier_relative_first_contact_claim_ledger.md for the claim record and
code/first_contact_lab.py for the finite laboratory whose computed
verdict these theorems carry).

The argument, staged on both sides:

  Side A (contact is achievable): the joint report of the two sides'
  reports always factors both demands (`joint_factors_both`), and it
  is the LEAST such report: a report decodes both demands' kernel
  inclusions iff it decodes the joint report's (`joint_least_iff`).
  A pure relabelling (gauge) of a report still decodes
  (`relabel_factors`).

  Side B (carrier-relative obstruction): a constant report admits no
  decision of a nonconstant demand (`no_decision_from_constant_report`),
  and two distinct demands over one constant report are
  nonidentifiable from the report alone: any report-only classifier
  misses at least one of them (`nonidentifiable_pair`).  The finite
  lost-bit obstruction itself is owned by
  `ReportFiberDescent.lost_bit_obstruction`; the fiber law is owned by
  `ReportFiberDescent.unique_decoder_iff` and
  `ObserverBridge.kerLE_of_translates` /
  `ObserverBridge.translates_of_kerLE_classical`.  This file adds only
  the verdict-shaped consequences; it does not re-prove the owners.

Scope: finite toy carriers, exactly as in WTFATA.lean.  These theorems
do NOT prove anything about real alien life, real SETI, or continuum
carriers; they fix the logical shape the finite laboratory computes
with.  AuthorityEffect: None.
-/

set_option autoImplicit false

namespace FirstContactVerdict

open ObserverBridge (KerLE Translates)

/-! ## Side A: the joint report is the universal shared carrier -/

/-- The joint report `(QA s, QB s)` factors both demands: a decoder
from the joint report to each side's report exists.  (Side A,
constructive, no axioms beyond the ambient definitions.) -/
theorem joint_factors_both {S OA OB : Type} (QA : S → OA) (QB : S → OB) :
    Translates (fun s => (QA s, QB s)) QA ∧
    Translates (fun s => (QA s, QB s)) QB :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

/-- The joint report is the least common refinement: kernel inclusion
for the joint report is exactly kernel inclusion for both reports.
So a shared carrier exists for a pair of demands iff some report
refines the joint report — the joint report is the cheapest report
that can possibly work, and no cleverer encoding does better. -/
theorem joint_least_iff {S OA OB OJ : Type} (QA : S → OA) (QB : S → OB)
    (J : S → OJ) :
    KerLE J (fun s => (QA s, QB s)) ↔ KerLE J QA ∧ KerLE J QB := by
  constructor
  · intro h
    constructor
    · intro s t hst
      exact congrArg Prod.fst (h s t hst)
    · intro s t hst
      exact congrArg Prod.snd (h s t hst)
  · rintro ⟨hA, hB⟩ s t hst
    exact Prod.ext (hA s t hst) (hB s t hst)

/-- Gauge corollary: a bijective relabelling of the received values
(the Bool swap, concretely) does not obstruct decoding.  What matters
is which distinctions survive, not what the values are called. -/
theorem relabel_factors (QA : Bool → Bool) :
    Translates (fun s => !(QA s)) QA :=
  ⟨fun b => !b, fun s => Bool.not_not (QA s)⟩

/-! ## Side B: erasure and nonidentifiability -/

/-- A constant report decides no nonconstant demand: there is no
function of the single received value that returns the demand at both
`false` and `true`.  This is the decision form of
`ReportFiberDescent.lost_bit_obstruction`. -/
theorem no_decision_from_constant_report :
    ¬ ∃ d : Unit → Bool, ∀ b : Bool, d () = b := by
  rintro ⟨d, hd⟩
  have h1 : d () = false := hd false
  have h2 : d () = true := hd true
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- Nonidentifiability, pair form: over the constant report, the two
demands `id` and `swap` on Bool are different demands, and no single
report-only classifier agrees with both.  Identification of which
demand the other side carries is impossible from this report class —
not unlikely, not hard: the classifier does not exist. -/
theorem nonidentifiable_pair :
    (fun b : Bool => b) ≠ (fun b : Bool => !b) ∧
    ¬ ∃ c : Unit → Bool,
        (∀ b : Bool, c () = b) ∧ (∀ b : Bool, c () = !b) := by
  constructor
  · intro h
    have := congrFun h false
    simp at this
  · rintro ⟨c, hc, -⟩
    have h1 : c () = false := hc false
    have h2 : c () = true := hc true
    rw [h1] at h2
    exact Bool.noConfusion h2

/-- The verdict, in one statement: for the constant report and the
identity demand, the obstruction side wins (no decoder, no decision);
for the joint report of the identity demand with itself, the contact
side wins (a decoder exists).  Which side wins is a property of the
report/demand pair, computed by the fiber condition — not of the
sender's intentions and not of the formula transmitted. -/
theorem verdict_pair :
    (¬ Translates (fun _ : Bool => ()) (fun b : Bool => b)) ∧
    Translates (fun b : Bool => (b, b)) (fun b : Bool => b) := by
  constructor
  · rintro ⟨T, hT⟩
    have h1 : T () = false := hT false
    have h2 : T () = true := hT true
    rw [h1] at h2
    exact Bool.noConfusion h2
  · exact ⟨Prod.fst, fun _ => rfl⟩

end FirstContactVerdict

#print axioms FirstContactVerdict.joint_factors_both
#print axioms FirstContactVerdict.joint_least_iff
#print axioms FirstContactVerdict.relabel_factors
#print axioms FirstContactVerdict.no_decision_from_constant_report
#print axioms FirstContactVerdict.nonidentifiable_pair
#print axioms FirstContactVerdict.verdict_pair
