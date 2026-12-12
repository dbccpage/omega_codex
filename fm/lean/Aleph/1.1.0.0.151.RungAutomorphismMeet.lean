import Aleph.«1.1.0.0.36.GenesisIsoTransport»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/RungAutomorphismMeet.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Which automorphisms of a regime survive an adding event

Source: legacy repository 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b,
paths `research/second_symmetry/lean/SecondSymmetry/IsoKernel.lean`, `Aut.lean`, `Grow.lean`,
`Meet.lean` and `Witness.lean`. This is a Lean 4.33 core-only reconstruction on Omega's carrier
`WdpBatch9.RungRegime` and on `RungIso.Iso`; the legacy `IsoKernel` is a verbatim copy of the
sealed `Iso`, so the structure is not redefined: an automorphism of `r` is a value of
`Iso r r`, and `GenesisIsoTransport.OneOrbit` reads orbits of those values.

Layer: formal distinction. The module says which supplied automorphisms of a regime are kept
by the events that add one element, and which automorphisms of the regime after come from one
before. It is not a structural obstruction, not an operational specification, not a performed
witnessing, and it states no count of automorphisms.

## Content

1. Definitions. `addInst`, `addRule`, `addReq` are the regimes after `admitInst`,
   `admitRuleAll`, `impose` once the guard of `stepRung` holds (`addInst_of_step`,
   `addRule_of_step`, `addReq_of_step` read the guard off the step). `instImg`, `reqImg` are the
   images of an instance and of a sorted requirement under an `Iso` (`RungIso.sortPair`). The
   automorphism `σ` FIXES an instance `e` when `instImg σ e = e`, a rule `f` when
   `σ.fmap f = f`, a requirement `q` when `reqImg σ q = q` (`InstFixes`, `RuleFixes`,
   `ReqFixes`). `SameMaps σ τ`: the four maps are equal. `Survives σ r'`: some `Iso r' r'` has
   the same four maps. `Agrees σ τ`: the four maps agree on the admitted data and forms of the
   regime before, nothing is asked outside them (`sameMaps_agrees`).
2. `supply_keeps`: a `supply` step returns the same regime, so every automorphism is kept (a
   direct consequence of the step, carried as a lemma). `datum_lift`, `form_lift`: for a
   regime whose listed instances and requirements satisfy the clauses named below (true of
   every well-formed regime), every automorphism has an extension, agreeing with it, to the regime
   after `admitDatum` (resp. `admitForm`) that fixes the new index. Both kinds lose none.
   `oneOrbit_datum_lift`: an orbit of two admitted data is still an orbit after `admitDatum`.
3. The meet theorems, one triple per kind. For `e` not already admitted and with admitted form
   and arguments: `inst_meet`, `rule_meet`, `req_meet` state that `σ` survives into the regime
   after exactly when it fixes `e`. `inst_meet_after`, `rule_meet_after`, `req_meet_after`: for
   `r` satisfying the one or two clauses named below (true of every well-formed `r`), an
   automorphism `τ` of the regime after fixes `e` exactly when it is the
   same four maps as some automorphism of `r` (it descends). `oneOrbit_fixer` keeps an orbit
   along a fixer. The cores are `*_agrees_fix`: if an automorphism before agrees with one after
   on the admitted data and forms, both fix `e`.
4. The six witnesses. "Lost": `σ ∈ Iso r r` that no `τ ∈ Iso (add r e) (add r e)` agrees with.
   "Gained": `τ ∈ Iso (add r e) (add r e)` that no `σ ∈ Iso r r` agrees with, that is, an
   automorphism of the regime after that is not the extension of any automorphism before. Both
   use `Agrees`, which is weaker than `SameMaps`, so the statements are the stronger ones. The
   witnesses are `inst_loss`, `inst_gain`, `rule_loss`, `rule_gain`, `req_loss`, `req_gain`,
   from `inst_lost_of_moved` and `inst_gained_of_moved` (and the rule and requirement
   analogues: an automorphism that moves `e` has no agreeing partner on the other side);
   `kinds_move_both_ways` collects them with the conditions "regime well formed, `e` new, `e`
   with admitted form and arguments". `meets_applied` applies the six meet statements to the
   loss regimes, so their hypotheses are jointly satisfiable. `WdpBatch10.rung5_symmetry_step_law_and_
   both_ways_witness` covers `admitInst` only and by an `S_3` count; it is cited, not restated.
5. Negative fixtures. `inst_meet_needs_new`, `rule_meet_needs_new`, `req_meet_needs_new`: an
   element already admitted, so `add r e = r`, an automorphism that survives and does not fix
   it (and, after, `τ` descends and does not fix it): the hypothesis "not already admitted" is
   needed by `*_meet` and `*_meet_after`. `inst_meet_needs_ok`, `rule_meet_needs_ok`,
   `req_meet_needs_ok`: an element with an outside index, a fixer that does not survive and a
   survivor that does not fix: the admitted-form-and-arguments hypotheses are needed.
   Clause table (each clause is isolated by a fixture where only it fails):
   `datum_lift` reads the instance-argument bound (`datum_lift_needs_wf`) and the two
   requirement bounds (`datum_lift_needs_reqs2` for `q.2 < data`, `datum_lift_needs_reqs1` for
   `q.1 < data`); `form_lift` reads "form in range or no arguments" for each instance
   (`form_lift_needs_wf`; the form-bound and arity clauses of `wf` each alone imply it (`form_hyp_of_formlt`, `form_hyp_of_arity`), so they
   are interchangeable) and reads no rule, requirement or `1 ≤ arity` clause;
   `inst_meet_after` reads the instance form bound (`inst_after_needs_formlt`) and argument
   bound (`inst_after_needs_wf`), not the arity equation; `rule_meet_after` reads the rule bound
   (`rule_after_needs_wf`); `req_meet_after` reads `q.1 < q.2` (`req_after_needs_sorted`) and
   `q.2 < data` (`req_after_needs_wf`). The form bound of `e` is isolated by
   `inst_meet_needs_hf` and `q.1 < q.2` of a new requirement by `req_meet_needs_sorted`. Each of
   these theorems has a corollary with `wf r` under the name ending `_of_wf`
   (`datum_lift_of_wf`, `form_lift_of_wf`, `inst_meet_after_of_wf`, `rule_meet_after_of_wf`,
   `req_meet_after_of_wf`). No theorem here reads the clause `1 ≤ arity` of `wf`.

## Admissions, by name

* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `M2_indexed_context_family`: through `GenesisIsoTransport` and `RungIso`, whose carrier is
  the indexed regime with `RungCtx` (this module reads no context itself).
* `M3_step_history_dynamics`: `stepRung` of WdpBatch9 is read for the guards and for the
  lifts (`datum_lift`, `form_lift`, `supply_keeps`, `addInst_of_step` and its two analogues).
* Chosen carrier: `RungRegime`, data and forms by `Nat` indices, lists for the components.
* Supplied maps: every `Iso` is supplied by the caller; the module builds one only from a
  fixing automorphism (`instExt` and its analogues), from an automorphism of the regime after
  (`instDesc` and its analogues), from an automorphism by `extFix`, and in the fixtures.
* `DecidableEq` on instances, rules, requirements: through `insertNew` of WdpBatch9.
* Chosen readout of "fixes": the three equations above. "Survives" is read as equality of the
  four maps; "agrees" as equality on the admitted ranges.
* No stake is used.

## Differences from the source, and what is not carried

* `Iso`, `isoRefl`, `sortPair`: cited from `RungIso` (`sym-automorphism-def`, a duplicate).
* The source states `*_fixed_of_survives`, `*_survives_of_fixed`, `*_descends_of_fixed` as
  three facts per kind and calls the pairs `*_meet`, `*_meet_after`. Here they are two iff
  statements per kind plus the `*_agrees_fix` cores.
* The source `Survives` is `SameMaps`. The meet theorems here use it too; the loss and gain
  witnesses use `Agrees`, which states more.
* `supply_keeps` is true by the definition of `stepRung` (`r' = r`); it is carried as a short
  lemma tied to the step, not as a result. `datum_lift`, `form_lift` take the step as a
  hypothesis; the source states them on `addDatum`, `addForm`.
* The meet hypotheses read "admitted form and arguments" (`e.1 < r.forms.length`, arguments
  below `r.data`; for requirements `q.1 < q.2 < r.data`), the guard of `stepRung`, and not
  the arity equation, which no proof here reads. The meet before needs no well-formedness of
  `r`.
* Not carried: counts of automorphisms; the composition of several events; the source's
  `inst_back` style helpers are restated as `inst_back`, `req_back` for `RungIso.Iso`.
* The lifts state `Agrees` plus the new index fixed and, as here constructed, the untouched
  maps equal as functions (`τ.fmap = σ.fmap` for the datum lift, `τ.dmap = σ.dmap` for the form
  lift), as in the source. The extended maps are `extFix`, the identity from the new index on;
  the source's `ext` is the same.
-/

namespace WitnessedDifference.RungAutomorphismMeet

open WitnessedDifference.WdpBatch9
open WitnessedDifference.RungIso

/-! ## 1. Regimes after an adding event, images, fixers -/

/-- The regime after admitting the instance `e` (when the guard of `stepRung` holds). -/
def addInst (r : RungRegime) (e : Nat × List Nat) : RungRegime :=
  { r with insts := insertNew r.insts e }

/-- The regime after admitting the uniform rule on form `f`. -/
def addRule (r : RungRegime) (f : Nat) : RungRegime :=
  { r with rules := insertNew r.rules f }

/-- The regime after imposing the requirement `q`. -/
def addReq (r : RungRegime) (q : Nat × Nat) : RungRegime :=
  { r with reqs := insertNew r.reqs q }

theorem mem_addInst {r : RungRegime} {e x : Nat × List Nat} :
    x ∈ (addInst r e).insts ↔ x ∈ r.insts ∨ x = e :=
  mem_insertNew

theorem mem_addRule {r : RungRegime} {f x : Nat} :
    x ∈ (addRule r f).rules ↔ x ∈ r.rules ∨ x = f :=
  mem_insertNew

theorem mem_addReq {r : RungRegime} {q x : Nat × Nat} :
    x ∈ (addReq r q).reqs ↔ x ∈ r.reqs ∨ x = q :=
  mem_insertNew

/-- A successful `admitInst` step lands on `addInst`, with the guard on the instance. -/
theorem addInst_of_step {r r' : RungRegime} {f : Nat} {args : List Nat}
    (hs : stepRung r (.admitInst f args) = some r') :
    f < r.forms.length ∧ (∀ x ∈ args, x < r.data) ∧ r' = addInst r (f, args) := by
  rcases step_cases hs with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨g, as, h, hg, hr⟩ | ⟨_, h, _⟩ |
    ⟨_, _, h, _⟩
  · cases h
  · cases h
  · cases h
  · cases h
    exact ⟨hg.1, hg.2.2, hr⟩
  · cases h
  · cases h

/-- A successful `admitRuleAll` step lands on `addRule`, with the guard on the form. -/
theorem addRule_of_step {r r' : RungRegime} {f : Nat}
    (hs : stepRung r (.admitRuleAll f) = some r') :
    f < r.forms.length ∧ r' = addRule r f := by
  rcases step_cases hs with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨g, h, hg, hr⟩ |
    ⟨_, _, h, _⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
    exact ⟨hg, hr⟩
  · cases h

/-- A successful `impose` step lands on `addReq`, with the guard on the pair. -/
theorem addReq_of_step {r r' : RungRegime} {i j : Nat}
    (hs : stepRung r (.impose i j) = some r') :
    (i < j ∧ j < r.data) ∧ r' = addReq r (i, j) := by
  rcases step_cases hs with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ |
    ⟨a, b, h, hg, hr⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
    exact ⟨hg, hr⟩

/-- The image of an instance: its form by `fmap`, every argument by `dmap`. -/
def instImg {r s : RungRegime} (σ : Iso r s) (e : Nat × List Nat) : Nat × List Nat :=
  (σ.fmap e.1, e.2.map σ.dmap)

/-- The image of a requirement, put in order again. -/
def reqImg {r s : RungRegime} (σ : Iso r s) (q : Nat × Nat) : Nat × Nat :=
  sortPair (σ.dmap q.1, σ.dmap q.2)

/-- `σ` fixes the instance `e`. -/
abbrev InstFixes {r s : RungRegime} (σ : Iso r s) (e : Nat × List Nat) : Prop :=
  instImg σ e = e

/-- `σ` fixes the rule on form `f`. -/
abbrev RuleFixes {r s : RungRegime} (σ : Iso r s) (f : Nat) : Prop :=
  σ.fmap f = f

/-- `σ` fixes the requirement `q`. -/
abbrev ReqFixes {r s : RungRegime} (σ : Iso r s) (q : Nat × Nat) : Prop :=
  reqImg σ q = q

/-- Two isomorphisms carry the same four maps. -/
def SameMaps {r s r' s' : RungRegime} (σ : Iso r s) (τ : Iso r' s') : Prop :=
  σ.dmap = τ.dmap ∧ σ.dinv = τ.dinv ∧ σ.fmap = τ.fmap ∧ σ.finv = τ.finv

/-- `τ` agrees with `σ` on the admitted data and forms of the regime `σ` is defined on:
the four maps are equal there and are not compared elsewhere. -/
def Agrees {r r' : RungRegime} (σ : Iso r r) (τ : Iso r' r') : Prop :=
  (∀ d, d < r.data → σ.dmap d = τ.dmap d ∧ σ.dinv d = τ.dinv d) ∧
  (∀ f, f < r.forms.length → σ.fmap f = τ.fmap f ∧ σ.finv f = τ.finv f)

/-- Equal maps agree. -/
theorem sameMaps_agrees {r r' : RungRegime} {σ : Iso r r} {τ : Iso r' r'}
    (h : SameMaps σ τ) : Agrees σ τ :=
  ⟨fun d _ => ⟨congrFun h.1 d, congrFun h.2.1 d⟩,
   fun f _ => ⟨congrFun h.2.2.1 f, congrFun h.2.2.2 f⟩⟩

/-- The automorphism `σ` of `r` survives into `r'` when some automorphism of `r'` carries the
same four maps. -/
def Survives {r : RungRegime} (σ : Iso r r) (r' : RungRegime) : Prop :=
  ∃ τ : Iso r' r', SameMaps σ τ

instance {r s : RungRegime} (σ : Iso r s) (e : Nat × List Nat) : Decidable (InstFixes σ e) := by
  unfold InstFixes; infer_instance

/-! ## 2. Round trips and agreement -/

/-- An admitted instance carried along `σ` and back along `σ.symm` returns. -/
theorem inst_back {r s : RungRegime} (σ : Iso r s) {e : Nat × List Nat}
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) :
    instImg σ.symm (instImg σ e) = e := by
  show (σ.finv (σ.fmap e.1), (e.2.map σ.dmap).map σ.dinv) = e
  rw [σ.finv_fmap e.1 hf, map_inv σ.dmap σ.dinv e.2 (fun a h => σ.dinv_dmap a (ha a h))]

/-- An admitted requirement carried along `σ` and back along `σ.symm` returns. -/
theorem req_back {r s : RungRegime} (σ : Iso r s) {q : Nat × Nat} (h1 : q.1 < q.2)
    (h2 : q.2 < r.data) : reqImg σ.symm (reqImg σ q) = q := by
  show sortPair (σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).1,
    σ.dinv (sortPair (σ.dmap q.1, σ.dmap q.2)).2) = q
  rw [sortPair_map σ.dinv (σ.dmap q.1, σ.dmap q.2)]
  show sortPair (σ.dinv (σ.dmap q.1), σ.dinv (σ.dmap q.2)) = q
  rw [σ.dinv_dmap q.1 (Nat.lt_trans h1 h2), σ.dinv_dmap q.2 h2]
  exact if_pos (Nat.le_of_lt h1)

/-- Agreeing automorphisms give an admitted instance the same image. -/
theorem inst_img_agree {r r' : RungRegime} {e : Nat × List Nat} (σ : Iso r r) (τ : Iso r' r')
    (hag : Agrees σ τ) (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) :
    instImg σ e = instImg τ e := by
  have e2 : e.2.map σ.dmap = e.2.map τ.dmap :=
    List.map_congr_left (fun a h => (hag.1 a (ha a h)).1)
  show (σ.fmap e.1, e.2.map σ.dmap) = (τ.fmap e.1, e.2.map τ.dmap)
  rw [(hag.2 e.1 hf).1, e2]

/-- Agreeing automorphisms give an admitted requirement the same image. -/
theorem req_img_agree {r r' : RungRegime} {q : Nat × Nat} (σ : Iso r r) (τ : Iso r' r')
    (hag : Agrees σ τ) (h1 : q.1 < q.2) (h2 : q.2 < r.data) :
    reqImg σ q = reqImg τ q := by
  show sortPair (σ.dmap q.1, σ.dmap q.2) = sortPair (τ.dmap q.1, τ.dmap q.2)
  rw [(hag.1 q.1 (Nat.lt_trans h1 h2)).1, (hag.1 q.2 h2).1]

/-- Core for instances: an automorphism before and one after that agree on the admitted data
and forms both fix a new instance `e`. -/
theorem inst_agrees_fix {r : RungRegime} {e : Nat × List Nat} (hnew : e ∉ r.insts)
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) (σ : Iso r r)
    (τ : Iso (addInst r e) (addInst r e)) (hag : Agrees σ τ) :
    InstFixes σ e ∧ InstFixes τ e := by
  have himg := inst_img_agree σ τ hag hf ha
  have h1 : instImg τ e ∈ insertNew r.insts e :=
    τ.insts_fwd e (mem_addInst.2 (Or.inr rfl))
  rcases mem_insertNew.1 h1 with hin | heq
  · rw [← himg] at hin
    have h2 : instImg σ.symm (instImg σ e) ∈ r.insts := σ.insts_bwd _ hin
    rw [inst_back σ hf ha] at h2
    exact absurd h2 hnew
  · exact ⟨himg.trans heq, heq⟩

/-- Core for rules. -/
theorem rule_agrees_fix {r : RungRegime} {f : Nat} (hnew : f ∉ r.rules)
    (hf : f < r.forms.length) (σ : Iso r r) (τ : Iso (addRule r f) (addRule r f))
    (hag : Agrees σ τ) : RuleFixes σ f ∧ RuleFixes τ f := by
  have e1 := (hag.2 f hf).1
  have h1 : τ.fmap f ∈ insertNew r.rules f := τ.rules_fwd f (mem_addRule.2 (Or.inr rfl))
  rw [← e1] at h1
  rcases mem_insertNew.1 h1 with hin | heq
  · have h2 := σ.rules_bwd _ hin
    rw [σ.finv_fmap f hf] at h2
    exact absurd h2 hnew
  · exact ⟨heq, e1.symm.trans heq⟩

/-- Core for requirements. -/
theorem req_agrees_fix {r : RungRegime} {q : Nat × Nat} (hnew : q ∉ r.reqs)
    (h1 : q.1 < q.2) (h2 : q.2 < r.data) (σ : Iso r r)
    (τ : Iso (addReq r q) (addReq r q)) (hag : Agrees σ τ) :
    ReqFixes σ q ∧ ReqFixes τ q := by
  have himg := req_img_agree σ τ hag h1 h2
  have h3 : reqImg τ q ∈ insertNew r.reqs q := τ.reqs_fwd q (mem_addReq.2 (Or.inr rfl))
  rcases mem_insertNew.1 h3 with hin | heq
  · rw [← himg] at hin
    have h4 : reqImg σ.symm (reqImg σ q) ∈ r.reqs := σ.reqs_bwd _ hin
    rw [req_back σ h1 h2] at h4
    exact absurd h4 hnew
  · exact ⟨himg.trans heq, heq⟩

/-! ## 3. Extending a fixer to the regime after -/

/-- A fixer of the instance `e` is an automorphism of the regime after, with the same maps. -/
def instExt {r : RungRegime} {e : Nat × List Nat} (hf : e.1 < r.forms.length)
    (ha : ∀ a ∈ e.2, a < r.data) (σ : Iso r r) (hfix : InstFixes σ e) :
    Iso (addInst r e) (addInst r e) where
  dmap := σ.dmap
  dinv := σ.dinv
  fmap := σ.fmap
  finv := σ.finv
  dmap_lt := σ.dmap_lt
  dinv_lt := σ.dinv_lt
  dinv_dmap := σ.dinv_dmap
  dmap_dinv := σ.dmap_dinv
  fmap_lt := σ.fmap_lt
  finv_lt := σ.finv_lt
  finv_fmap := σ.finv_fmap
  fmap_finv := σ.fmap_finv
  arity := σ.arity
  insts_fwd := fun p hp => by
    rcases mem_addInst.1 hp with h | h
    · exact mem_addInst.2 (Or.inl (σ.insts_fwd p h))
    · rw [h]; exact mem_addInst.2 (Or.inr hfix)
  insts_bwd := fun p hp => by
    rcases mem_addInst.1 hp with h | h
    · exact mem_addInst.2 (Or.inl (σ.insts_bwd p h))
    · have hb := inst_back σ hf ha
      rw [hfix] at hb
      rw [h]; exact mem_addInst.2 (Or.inr hb)
  rules_fwd := σ.rules_fwd
  rules_bwd := σ.rules_bwd
  reqs_fwd := σ.reqs_fwd
  reqs_bwd := σ.reqs_bwd

/-- A fixer of the rule on form `f` is an automorphism of the regime after. -/
def ruleExt {r : RungRegime} {f : Nat} (hf : f < r.forms.length) (σ : Iso r r)
    (hfix : RuleFixes σ f) : Iso (addRule r f) (addRule r f) where
  dmap := σ.dmap
  dinv := σ.dinv
  fmap := σ.fmap
  finv := σ.finv
  dmap_lt := σ.dmap_lt
  dinv_lt := σ.dinv_lt
  dinv_dmap := σ.dinv_dmap
  dmap_dinv := σ.dmap_dinv
  fmap_lt := σ.fmap_lt
  finv_lt := σ.finv_lt
  finv_fmap := σ.finv_fmap
  fmap_finv := σ.fmap_finv
  arity := σ.arity
  insts_fwd := σ.insts_fwd
  insts_bwd := σ.insts_bwd
  rules_fwd := fun g hg => by
    rcases mem_addRule.1 hg with h | h
    · exact mem_addRule.2 (Or.inl (σ.rules_fwd g h))
    · rw [h]; exact mem_addRule.2 (Or.inr hfix)
  rules_bwd := fun g hg => by
    rcases mem_addRule.1 hg with h | h
    · exact mem_addRule.2 (Or.inl (σ.rules_bwd g h))
    · have hb := σ.finv_fmap f hf
      rw [hfix] at hb
      rw [h]; exact mem_addRule.2 (Or.inr hb)
  reqs_fwd := σ.reqs_fwd
  reqs_bwd := σ.reqs_bwd

/-- A fixer of the requirement `q` is an automorphism of the regime after. -/
def reqExt {r : RungRegime} {q : Nat × Nat} (h1 : q.1 < q.2) (h2 : q.2 < r.data)
    (σ : Iso r r) (hfix : ReqFixes σ q) : Iso (addReq r q) (addReq r q) where
  dmap := σ.dmap
  dinv := σ.dinv
  fmap := σ.fmap
  finv := σ.finv
  dmap_lt := σ.dmap_lt
  dinv_lt := σ.dinv_lt
  dinv_dmap := σ.dinv_dmap
  dmap_dinv := σ.dmap_dinv
  fmap_lt := σ.fmap_lt
  finv_lt := σ.finv_lt
  finv_fmap := σ.finv_fmap
  fmap_finv := σ.fmap_finv
  arity := σ.arity
  insts_fwd := σ.insts_fwd
  insts_bwd := σ.insts_bwd
  rules_fwd := σ.rules_fwd
  rules_bwd := σ.rules_bwd
  reqs_fwd := fun p hp => by
    rcases mem_addReq.1 hp with h | h
    · exact mem_addReq.2 (Or.inl (σ.reqs_fwd p h))
    · rw [h]; exact mem_addReq.2 (Or.inr hfix)
  reqs_bwd := fun p hp => by
    rcases mem_addReq.1 hp with h | h
    · exact mem_addReq.2 (Or.inl (σ.reqs_bwd p h))
    · have hb := req_back σ h1 h2
      rw [hfix] at hb
      rw [h]; exact mem_addReq.2 (Or.inr hb)

/-! ## 4. The meet theorems: before -/

/-- Meet before, instances: for a new instance with admitted form and arguments, an
automorphism survives into the regime after exactly when it fixes the instance. -/
theorem inst_meet {r : RungRegime} {e : Nat × List Nat} (hnew : e ∉ r.insts)
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) (σ : Iso r r) :
    Survives σ (addInst r e) ↔ InstFixes σ e :=
  ⟨fun ⟨τ, hs⟩ => (inst_agrees_fix hnew hf ha σ τ (sameMaps_agrees hs)).1,
   fun hfix => ⟨instExt hf ha σ hfix, rfl, rfl, rfl, rfl⟩⟩

/-- Meet before, rules. -/
theorem rule_meet {r : RungRegime} {f : Nat} (hnew : f ∉ r.rules) (hf : f < r.forms.length)
    (σ : Iso r r) : Survives σ (addRule r f) ↔ RuleFixes σ f :=
  ⟨fun ⟨τ, hs⟩ => (rule_agrees_fix hnew hf σ τ (sameMaps_agrees hs)).1,
   fun hfix => ⟨ruleExt hf σ hfix, rfl, rfl, rfl, rfl⟩⟩

/-- Meet before, requirements (sorted pairs). -/
theorem req_meet {r : RungRegime} {q : Nat × Nat} (hnew : q ∉ r.reqs) (h1 : q.1 < q.2)
    (h2 : q.2 < r.data) (σ : Iso r r) : Survives σ (addReq r q) ↔ ReqFixes σ q :=
  ⟨fun ⟨τ, hs⟩ => (req_agrees_fix hnew h1 h2 σ τ (sameMaps_agrees hs)).1,
   fun hfix => ⟨reqExt h1 h2 σ hfix, rfl, rfl, rfl, rfl⟩⟩

/-- The loss reading of the meet: a non-fixer has no agreeing automorphism after, however the
maps are chosen outside the admitted ranges. -/
theorem inst_lost_of_moved {r : RungRegime} {e : Nat × List Nat} (hnew : e ∉ r.insts)
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) (σ : Iso r r)
    (hmv : ¬ InstFixes σ e) : ¬ ∃ τ : Iso (addInst r e) (addInst r e), Agrees σ τ :=
  fun ⟨τ, hag⟩ => hmv (inst_agrees_fix hnew hf ha σ τ hag).1

theorem rule_lost_of_moved {r : RungRegime} {f : Nat} (hnew : f ∉ r.rules)
    (hf : f < r.forms.length) (σ : Iso r r) (hmv : ¬ RuleFixes σ f) :
    ¬ ∃ τ : Iso (addRule r f) (addRule r f), Agrees σ τ :=
  fun ⟨τ, hag⟩ => hmv (rule_agrees_fix hnew hf σ τ hag).1

theorem req_lost_of_moved {r : RungRegime} {q : Nat × Nat} (hnew : q ∉ r.reqs)
    (h1 : q.1 < q.2) (h2 : q.2 < r.data) (σ : Iso r r) (hmv : ¬ ReqFixes σ q) :
    ¬ ∃ τ : Iso (addReq r q) (addReq r q), Agrees σ τ :=
  fun ⟨τ, hag⟩ => hmv (req_agrees_fix hnew h1 h2 σ τ hag).1

/-! ## 5. The meet theorems: after (descent) -/

/-- An automorphism of the regime after that fixes `e` is, with the same maps, one before. -/
def instDesc {r : RungRegime} {e : Nat × List Nat}
    (hI : ∀ p ∈ r.insts, p.1 < r.forms.length ∧ ∀ a ∈ p.2, a < r.data) (hf : e.1 < r.forms.length)
    (ha : ∀ a ∈ e.2, a < r.data) (τ : Iso (addInst r e) (addInst r e))
    (hfix : InstFixes τ e) : Iso r r where
  dmap := τ.dmap
  dinv := τ.dinv
  fmap := τ.fmap
  finv := τ.finv
  dmap_lt := τ.dmap_lt
  dinv_lt := τ.dinv_lt
  dinv_dmap := τ.dinv_dmap
  dmap_dinv := τ.dmap_dinv
  fmap_lt := τ.fmap_lt
  finv_lt := τ.finv_lt
  finv_fmap := τ.finv_fmap
  fmap_finv := τ.fmap_finv
  arity := τ.arity
  insts_fwd := fun p hp => by
    have hw := hI p hp
    have h1 : instImg τ p ∈ insertNew r.insts e := τ.insts_fwd p (mem_addInst.2 (Or.inl hp))
    rcases mem_insertNew.1 h1 with h | heq
    · exact h
    · have b1 := inst_back τ hw.1 hw.2
      have b2 := inst_back τ hf ha
      rw [heq] at b1
      rw [hfix] at b2
      have hpe : p = e := b1.symm.trans b2
      show instImg τ p ∈ r.insts
      rw [heq, ← hpe]; exact hp
  insts_bwd := fun p hp => by
    have hw := hI p hp
    have h1 : instImg τ.symm p ∈ insertNew r.insts e :=
      τ.insts_bwd p (mem_addInst.2 (Or.inl hp))
    rcases mem_insertNew.1 h1 with h | heq
    · exact h
    · have b1 : instImg τ.symm.symm (instImg τ.symm p) = p := inst_back τ.symm hw.1 hw.2
      have b2 : instImg τ.symm.symm e = e := hfix
      rw [heq] at b1
      have hpe : p = e := b1.symm.trans b2
      show instImg τ.symm p ∈ r.insts
      rw [heq, ← hpe]; exact hp
  rules_fwd := τ.rules_fwd
  rules_bwd := τ.rules_bwd
  reqs_fwd := τ.reqs_fwd
  reqs_bwd := τ.reqs_bwd

/-- Descent for rules. -/
def ruleDesc {r : RungRegime} {f0 : Nat} (hR : ∀ f ∈ r.rules, f < r.forms.length) (hf0 : f0 < r.forms.length)
    (τ : Iso (addRule r f0) (addRule r f0)) (hfix : RuleFixes τ f0) : Iso r r where
  dmap := τ.dmap
  dinv := τ.dinv
  fmap := τ.fmap
  finv := τ.finv
  dmap_lt := τ.dmap_lt
  dinv_lt := τ.dinv_lt
  dinv_dmap := τ.dinv_dmap
  dmap_dinv := τ.dmap_dinv
  fmap_lt := τ.fmap_lt
  finv_lt := τ.finv_lt
  finv_fmap := τ.finv_fmap
  fmap_finv := τ.fmap_finv
  arity := τ.arity
  insts_fwd := τ.insts_fwd
  insts_bwd := τ.insts_bwd
  rules_fwd := fun f hp => by
    have hfl := hR f hp
    have h1 : τ.fmap f ∈ insertNew r.rules f0 := τ.rules_fwd f (mem_addRule.2 (Or.inl hp))
    rcases mem_insertNew.1 h1 with h | heq
    · exact h
    · have b1 : τ.finv (τ.fmap f) = f := τ.finv_fmap f hfl
      have b2 : τ.finv (τ.fmap f0) = f0 := τ.finv_fmap f0 hf0
      rw [heq] at b1
      rw [hfix] at b2
      have hpe : f = f0 := b1.symm.trans b2
      rw [heq, ← hpe]; exact hp
  rules_bwd := fun f hp => by
    have hfl := hR f hp
    have h1 : τ.finv f ∈ insertNew r.rules f0 := τ.rules_bwd f (mem_addRule.2 (Or.inl hp))
    rcases mem_insertNew.1 h1 with h | heq
    · exact h
    · have b1 : τ.fmap (τ.finv f) = f := τ.fmap_finv f hfl
      rw [heq, hfix] at b1
      rw [heq, b1]; exact hp
  reqs_fwd := τ.reqs_fwd
  reqs_bwd := τ.reqs_bwd

/-- Descent for requirements. -/
def reqDesc {r : RungRegime} {q0 : Nat × Nat} (hQ : ∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data)
    (h1 : q0.1 < q0.2)
    (h2 : q0.2 < r.data) (τ : Iso (addReq r q0) (addReq r q0)) (hfix : ReqFixes τ q0) :
    Iso r r where
  dmap := τ.dmap
  dinv := τ.dinv
  fmap := τ.fmap
  finv := τ.finv
  dmap_lt := τ.dmap_lt
  dinv_lt := τ.dinv_lt
  dinv_dmap := τ.dinv_dmap
  dmap_dinv := τ.dmap_dinv
  fmap_lt := τ.fmap_lt
  finv_lt := τ.finv_lt
  finv_fmap := τ.finv_fmap
  fmap_finv := τ.fmap_finv
  arity := τ.arity
  insts_fwd := τ.insts_fwd
  insts_bwd := τ.insts_bwd
  rules_fwd := τ.rules_fwd
  rules_bwd := τ.rules_bwd
  reqs_fwd := fun q hp => by
    obtain ⟨g1, g2⟩ := hQ q hp
    have h3 : reqImg τ q ∈ insertNew r.reqs q0 := τ.reqs_fwd q (mem_addReq.2 (Or.inl hp))
    rcases mem_insertNew.1 h3 with h | heq
    · exact h
    · have b1 := req_back τ g1 g2
      have b2 := req_back τ h1 h2
      rw [heq] at b1
      rw [hfix] at b2
      have hpe : q = q0 := b1.symm.trans b2
      show reqImg τ q ∈ r.reqs
      rw [heq, ← hpe]; exact hp
  reqs_bwd := fun q hp => by
    obtain ⟨g1, g2⟩ := hQ q hp
    have h3 : reqImg τ.symm q ∈ insertNew r.reqs q0 :=
      τ.reqs_bwd q (mem_addReq.2 (Or.inl hp))
    rcases mem_insertNew.1 h3 with h | heq
    · exact h
    · have b1 : reqImg τ.symm.symm (reqImg τ.symm q) = q := req_back τ.symm g1 g2
      have b2 : reqImg τ.symm.symm q0 = q0 := hfix
      rw [heq] at b1
      have hpe : q = q0 := b1.symm.trans b2
      show reqImg τ.symm q ∈ r.reqs
      rw [heq, ← hpe]; exact hp

/-- Meet after, instances: for a regime whose instances have admitted form and arguments and a new instance with admitted form and
arguments, an automorphism of the regime after fixes the instance exactly when its four maps
are those of an automorphism before. -/
theorem inst_meet_after {r : RungRegime} {e : Nat × List Nat}
    (hI : ∀ p ∈ r.insts, p.1 < r.forms.length ∧ ∀ a ∈ p.2, a < r.data) (hnew : e ∉ r.insts)
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data)
    (τ : Iso (addInst r e) (addInst r e)) :
    InstFixes τ e ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  ⟨fun hfix => ⟨instDesc hI hf ha τ hfix, rfl, rfl, rfl, rfl⟩,
   fun ⟨σ, hs⟩ => (inst_agrees_fix hnew hf ha σ τ (sameMaps_agrees hs)).2⟩

/-- Meet after, rules. -/
theorem rule_meet_after {r : RungRegime} {f : Nat}
    (hR : ∀ f ∈ r.rules, f < r.forms.length) (hnew : f ∉ r.rules)
    (hf : f < r.forms.length) (τ : Iso (addRule r f) (addRule r f)) :
    RuleFixes τ f ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  ⟨fun hfix => ⟨ruleDesc hR hf τ hfix, rfl, rfl, rfl, rfl⟩,
   fun ⟨σ, hs⟩ => (rule_agrees_fix hnew hf σ τ (sameMaps_agrees hs)).2⟩

/-- Meet after, requirements. -/
theorem req_meet_after {r : RungRegime} {q : Nat × Nat}
    (hQ : ∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) (hnew : q ∉ r.reqs)
    (h1 : q.1 < q.2) (h2 : q.2 < r.data) (τ : Iso (addReq r q) (addReq r q)) :
    ReqFixes τ q ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  ⟨fun hfix => ⟨reqDesc hQ h1 h2 τ hfix, rfl, rfl, rfl, rfl⟩,
   fun ⟨σ, hs⟩ => (req_agrees_fix hnew h1 h2 σ τ (sameMaps_agrees hs)).2⟩

/-- `inst_meet_after` for a well-formed regime (the arity clause is not read). -/
theorem inst_meet_after_of_wf {r : RungRegime} {e : Nat × List Nat} (hwf : wf r)
    (hnew : e ∉ r.insts) (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data)
    (τ : Iso (addInst r e) (addInst r e)) :
    InstFixes τ e ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  inst_meet_after (fun p hp => ⟨(hwf.1 p hp).1, (hwf.1 p hp).2.2⟩) hnew hf ha τ

/-- `rule_meet_after` for a well-formed regime. -/
theorem rule_meet_after_of_wf {r : RungRegime} {f : Nat} (hwf : wf r) (hnew : f ∉ r.rules)
    (hf : f < r.forms.length) (τ : Iso (addRule r f) (addRule r f)) :
    RuleFixes τ f ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  rule_meet_after hwf.2.1 hnew hf τ

/-- `req_meet_after` for a well-formed regime. -/
theorem req_meet_after_of_wf {r : RungRegime} {q : Nat × Nat} (hwf : wf r) (hnew : q ∉ r.reqs)
    (h1 : q.1 < q.2) (h2 : q.2 < r.data) (τ : Iso (addReq r q) (addReq r q)) :
    ReqFixes τ q ↔ ∃ σ : Iso r r, SameMaps σ τ :=
  req_meet_after hwf.2.2.1 hnew h1 h2 τ

/-- The gain reading of the meet after: an automorphism of the regime after that moves a new
instance is not the extension of any automorphism before, however its maps are chosen outside
the admitted ranges. -/
theorem inst_gained_of_moved {r : RungRegime} {e : Nat × List Nat} (hnew : e ∉ r.insts)
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data)
    (τ : Iso (addInst r e) (addInst r e)) (hmv : ¬ InstFixes τ e) :
    ¬ ∃ σ : Iso r r, Agrees σ τ :=
  fun ⟨σ, hag⟩ => hmv (inst_agrees_fix hnew hf ha σ τ hag).2

theorem rule_gained_of_moved {r : RungRegime} {f : Nat} (hnew : f ∉ r.rules)
    (hf : f < r.forms.length) (τ : Iso (addRule r f) (addRule r f)) (hmv : ¬ RuleFixes τ f) :
    ¬ ∃ σ : Iso r r, Agrees σ τ :=
  fun ⟨σ, hag⟩ => hmv (rule_agrees_fix hnew hf σ τ hag).2

theorem req_gained_of_moved {r : RungRegime} {q : Nat × Nat} (hnew : q ∉ r.reqs)
    (h1 : q.1 < q.2) (h2 : q.2 < r.data) (τ : Iso (addReq r q) (addReq r q))
    (hmv : ¬ ReqFixes τ q) : ¬ ∃ σ : Iso r r, Agrees σ τ :=
  fun ⟨σ, hag⟩ => hmv (req_agrees_fix hnew h1 h2 σ τ hag).2

/-- Orbit membership carried by a fixer: if `σ` fixes the instance `e` and sends `i` to `j`,
then `i` and `j` are in one orbit of the regime after
(`GenesisIsoTransport.OneOrbit`). -/
theorem oneOrbit_fixer {r : RungRegime} {e : Nat × List Nat}
    (hf : e.1 < r.forms.length) (ha : ∀ a ∈ e.2, a < r.data) (σ : Iso r r)
    (hfix : InstFixes σ e) {i j : Nat} (hij : σ.dmap i = j) :
    WitnessedDifference.GenesisIsoTransport.OneOrbit (addInst r e) i j :=
  ⟨instExt hf ha σ hfix, hij⟩

/-! ## 6. Supply, datum and form lose no automorphism -/

/-- A supply step returns the regime, so it keeps every automorphism. -/
theorem supply_keeps {r r' : RungRegime} {t : Nat} (hs : stepRung r (.supply t) = some r')
    (σ : Iso r r) : r' = r ∧ Survives σ r' := by
  have h : r' = r := (Option.some.inj hs).symm
  subst h
  exact ⟨rfl, σ, rfl, rfl, rfl, rfl⟩

/-- The map `g` below `n`, the identity from `n` on. -/
def extFix (n : Nat) (g : Nat → Nat) (d : Nat) : Nat :=
  if d < n then g d else d

theorem extFix_lt {n : Nat} {g : Nat → Nat} {d : Nat} (h : d < n) : extFix n g d = g d :=
  if_pos h

theorem extFix_ge {n : Nat} {g : Nat → Nat} {d : Nat} (h : ¬ d < n) : extFix n g d = d :=
  if_neg h

/-- An extension keeps the range. -/
theorem extFix_range {n : Nat} {g : Nat → Nat} (hg : ∀ d, d < n → g d < n) :
    ∀ d, d < n + 1 → extFix n g d < n + 1 := by
  intro d hd
  cases Decidable.em (d < n) with
  | inl hl => rw [extFix_lt hl]; exact Nat.lt_succ_of_lt (hg d hl)
  | inr hl => rw [extFix_ge hl]; exact hd

/-- Extensions of two maps that undo each other undo each other. -/
theorem extFix_inv {n : Nat} {g h : Nat → Nat} (hg : ∀ d, d < n → g d < n)
    (hgh : ∀ d, d < n → h (g d) = d) :
    ∀ d, d < n + 1 → extFix n h (extFix n g d) = d := by
  intro d _
  cases Decidable.em (d < n) with
  | inl hl => rw [extFix_lt hl, extFix_lt (hg d hl)]; exact hgh d hl
  | inr hl => rw [extFix_ge hl, extFix_ge hl]

/-- After `admitDatum`, every automorphism of a regime whose instance arguments and
requirement components are below `data` has an agreeing automorphism that fixes the new datum
index, and keeps the form maps as functions. -/
theorem datum_lift {r r' : RungRegime} (hI : ∀ p ∈ r.insts, ∀ a ∈ p.2, a < r.data)
    (hR : ∀ q ∈ r.reqs, q.1 < r.data ∧ q.2 < r.data) (hs : stepRung r .admitDatum = some r')
    (σ : Iso r r) :
    ∃ τ : Iso r' r', Agrees σ τ ∧ τ.fmap = σ.fmap ∧ τ.finv = σ.finv ∧
      τ.dmap r.data = r.data ∧ τ.dinv r.data = r.data := by
  have hr : r' = { r with data := r.data + 1 } := (Option.some.inj hs).symm
  subst hr
  refine ⟨⟨extFix r.data σ.dmap, extFix r.data σ.dinv, σ.fmap, σ.finv, ?_, ?_, ?_, ?_,
    σ.fmap_lt, σ.finv_lt, σ.finv_fmap, σ.fmap_finv, σ.arity, ?_, ?_, σ.rules_fwd,
    σ.rules_bwd, ?_, ?_⟩, ?_, rfl, rfl, ?_, ?_⟩
  · exact extFix_range σ.dmap_lt
  · exact extFix_range σ.dinv_lt
  · exact extFix_inv σ.dmap_lt σ.dinv_dmap
  · exact extFix_inv σ.dinv_lt σ.dmap_dinv
  · intro p hp
    have hw := hI p hp
    have e : p.2.map (extFix r.data σ.dmap) = p.2.map σ.dmap :=
      List.map_congr_left (fun a h => extFix_lt (hw a h))
    show (σ.fmap p.1, p.2.map (extFix r.data σ.dmap)) ∈ r.insts
    rw [e]; exact σ.insts_fwd p hp
  · intro p hp
    have hw := hI p hp
    have e : p.2.map (extFix r.data σ.dinv) = p.2.map σ.dinv :=
      List.map_congr_left (fun a h => extFix_lt (hw a h))
    show (σ.finv p.1, p.2.map (extFix r.data σ.dinv)) ∈ r.insts
    rw [e]; exact σ.insts_bwd p hp
  · intro q hq
    have hw := hR q hq
    have e1 : extFix r.data σ.dmap q.1 = σ.dmap q.1 := extFix_lt hw.1
    have e2 : extFix r.data σ.dmap q.2 = σ.dmap q.2 := extFix_lt hw.2
    show sortPair (extFix r.data σ.dmap q.1, extFix r.data σ.dmap q.2) ∈ r.reqs
    rw [e1, e2]; exact σ.reqs_fwd q hq
  · intro q hq
    have hw := hR q hq
    have e1 : extFix r.data σ.dinv q.1 = σ.dinv q.1 := extFix_lt hw.1
    have e2 : extFix r.data σ.dinv q.2 = σ.dinv q.2 := extFix_lt hw.2
    show sortPair (extFix r.data σ.dinv q.1, extFix r.data σ.dinv q.2) ∈ r.reqs
    rw [e1, e2]; exact σ.reqs_bwd q hq
  · exact ⟨fun d hd => ⟨(extFix_lt hd).symm, (extFix_lt hd).symm⟩, fun f _ => ⟨rfl, rfl⟩⟩
  · exact extFix_ge (Nat.lt_irrefl _)
  · exact extFix_ge (Nat.lt_irrefl _)

/-- After `admitForm`, every automorphism of a regime whose instances have a form in
range or no arguments has an agreeing automorphism that fixes the new form index, and keeps the
datum maps as functions. -/
theorem form_lift {r r' : RungRegime} {a : Nat}
    (hI : ∀ p ∈ r.insts, p.1 < r.forms.length ∨ p.2 = [])
    (hs : stepRung r (.admitForm a) = some r') (σ : Iso r r) :
    ∃ τ : Iso r' r', Agrees σ τ ∧ τ.dmap = σ.dmap ∧ τ.dinv = σ.dinv ∧
      τ.fmap r.forms.length = r.forms.length ∧
      τ.finv r.forms.length = r.forms.length := by
  have hr : r' = { r with forms := r.forms ++ [a] } := by
    rcases step_cases hs with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨b, h, _, hr⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ |
      ⟨_, _, h, _⟩
    · cases h
    · cases h
    · cases h; exact hr
    · cases h
    · cases h
    · cases h
  subst hr
  have hlen : (r.forms ++ [a]).length = r.forms.length + 1 := List.length_append ..
  refine ⟨⟨σ.dmap, σ.dinv, extFix r.forms.length σ.fmap, extFix r.forms.length σ.finv,
    σ.dmap_lt, σ.dinv_lt, σ.dinv_dmap, σ.dmap_dinv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    σ.reqs_fwd, σ.reqs_bwd⟩, ?_, rfl, rfl, ?_, ?_⟩
  · show ∀ f, f < (r.forms ++ [a]).length → _ < (r.forms ++ [a]).length
    rw [hlen]; exact extFix_range σ.fmap_lt
  · show ∀ f, f < (r.forms ++ [a]).length → _ < (r.forms ++ [a]).length
    rw [hlen]; exact extFix_range σ.finv_lt
  · show ∀ f, f < (r.forms ++ [a]).length → _ = f
    rw [hlen]; exact extFix_inv σ.fmap_lt σ.finv_fmap
  · show ∀ f, f < (r.forms ++ [a]).length → _ = f
    rw [hlen]; exact extFix_inv σ.finv_lt σ.fmap_finv
  · intro f hf
    have hf' : f < r.forms.length + 1 := by rw [← hlen]; exact hf
    show (r.forms ++ [a]).getD (extFix r.forms.length σ.fmap f) 0 = (r.forms ++ [a]).getD f 0
    cases Decidable.em (f < r.forms.length) with
    | inl hl =>
      rw [extFix_lt hl, getD_append_lt r.forms a (σ.fmap_lt f hl), getD_append_lt r.forms a hl]
      exact σ.arity f hl
    | inr hl => rw [extFix_ge hl]
  · intro p hp
    show (extFix r.forms.length σ.fmap p.1, p.2.map σ.dmap) ∈ r.insts
    by_cases hl : p.1 < r.forms.length
    · rw [extFix_lt hl]; exact σ.insts_fwd p hp
    · have hw : p.2 = [] := (hI p hp).resolve_left hl
      rw [extFix_ge hl, hw, List.map_nil]
      exact (Prod.ext rfl hw.symm : (p.1, ([] : List Nat)) = p) ▸ hp
  · intro p hp
    show (extFix r.forms.length σ.finv p.1, p.2.map σ.dinv) ∈ r.insts
    by_cases hl : p.1 < r.forms.length
    · rw [extFix_lt hl]; exact σ.insts_bwd p hp
    · have hw : p.2 = [] := (hI p hp).resolve_left hl
      rw [extFix_ge hl, hw, List.map_nil]
      exact (Prod.ext rfl hw.symm : (p.1, ([] : List Nat)) = p) ▸ hp
  · intro f hf
    show extFix r.forms.length σ.fmap f ∈ r.rules
    by_cases hl : f < r.forms.length
    · rw [extFix_lt hl]; exact σ.rules_fwd f hf
    · rw [extFix_ge hl]; exact hf
  · intro f hf
    show extFix r.forms.length σ.finv f ∈ r.rules
    by_cases hl : f < r.forms.length
    · rw [extFix_lt hl]; exact σ.rules_bwd f hf
    · rw [extFix_ge hl]; exact hf
  · exact ⟨fun d _ => ⟨rfl, rfl⟩, fun f hf => ⟨(extFix_lt hf).symm, (extFix_lt hf).symm⟩⟩
  · exact extFix_ge (Nat.lt_irrefl _)
  · exact extFix_ge (Nat.lt_irrefl _)

/-- The form-bound clause alone gives the hypothesis of `form_lift`. -/
theorem form_hyp_of_formlt {r : RungRegime} (h : ∀ p ∈ r.insts, p.1 < r.forms.length) :
    ∀ p ∈ r.insts, p.1 < r.forms.length ∨ p.2 = [] :=
  fun p hp => Or.inl (h p hp)

/-- The arity clause alone gives the hypothesis of `form_lift`: a form index outside the
list has arity `0`, so the argument list is empty. -/
theorem form_hyp_of_arity {r : RungRegime}
    (h : ∀ p ∈ r.insts, p.2.length = r.forms.getD p.1 0) :
    ∀ p ∈ r.insts, p.1 < r.forms.length ∨ p.2 = [] := by
  intro p hp
  cases Decidable.em (p.1 < r.forms.length) with
  | inl hl => exact Or.inl hl
  | inr hl =>
    right
    have h1 := h p hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at h1
    exact List.length_eq_zero_iff.1 h1

/-- `datum_lift` for a well-formed regime. -/
theorem datum_lift_of_wf {r r' : RungRegime} (hwf : wf r)
    (hs : stepRung r .admitDatum = some r') (σ : Iso r r) :
    ∃ τ : Iso r' r', Agrees σ τ ∧ τ.fmap = σ.fmap ∧ τ.finv = σ.finv ∧
      τ.dmap r.data = r.data ∧ τ.dinv r.data = r.data :=
  datum_lift (fun p hp => (hwf.1 p hp).2.2)
    (fun q hq => ⟨Nat.lt_trans (hwf.2.2.1 q hq).1 (hwf.2.2.1 q hq).2, (hwf.2.2.1 q hq).2⟩)
    hs σ

/-- `form_lift` for a well-formed regime. -/
theorem form_lift_of_wf {r r' : RungRegime} {a : Nat} (hwf : wf r)
    (hs : stepRung r (.admitForm a) = some r') (σ : Iso r r) :
    ∃ τ : Iso r' r', Agrees σ τ ∧ τ.dmap = σ.dmap ∧ τ.dinv = σ.dinv ∧
      τ.fmap r.forms.length = r.forms.length ∧
      τ.finv r.forms.length = r.forms.length :=
  form_lift (fun p hp => Or.inl (hwf.1 p hp).1) hs σ

/-- An orbit of two admitted data stays an orbit after `admitDatum`, under the two
hypotheses of `datum_lift`. -/
theorem oneOrbit_datum_lift {r r' : RungRegime}
    (hI : ∀ p ∈ r.insts, ∀ a ∈ p.2, a < r.data) (hR : ∀ q ∈ r.reqs, q.1 < r.data ∧ q.2 < r.data)
    (hs : stepRung r .admitDatum = some r') {i j : Nat} (hi : i < r.data)
    (h : WitnessedDifference.GenesisIsoTransport.OneOrbit r i j) :
    WitnessedDifference.GenesisIsoTransport.OneOrbit r' i j := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hag, _⟩ := datum_lift hI hR hs σ
  exact ⟨τ, by rw [← (hag.1 i hi).1]; exact hσ⟩

/-! ## 7. Fixtures: the six loss and gain witnesses -/

/-- Exchange of `0` and `1`. -/
def swap01 (d : Nat) : Nat := if d = 0 then 1 else if d = 1 then 0 else d
/-- Exchange of `1` and `2`. -/
def swap12 (d : Nat) : Nat := if d = 1 then 2 else if d = 2 then 1 else d
/-- Exchange of `0` and `2`. -/
def swap02 (d : Nat) : Nat := if d = 0 then 2 else if d = 2 then 0 else d

/-- An isomorphism from four maps, the fifteen conditions closed by `decide`. -/
local macro "mkIso " a:term:max ", " b:term:max ", " c:term:max ", " d:term:max : term =>
  `(⟨$a, $b, $c, $d, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩)

/-- Two data, one unary form, no instance. -/
def lossInstR : RungRegime := ⟨2, [1], [], [], []⟩
/-- The swap of the two data is an automorphism of `lossInstR`. -/
def lossInstAut : Iso lossInstR lossInstR := mkIso swap01, swap01, id, id

/-- Admitting `(0, [0])` loses the swap: no automorphism after agrees with it. -/
theorem inst_loss :
    ¬ ∃ τ : Iso (addInst lossInstR (0, [0])) (addInst lossInstR (0, [0])), Agrees lossInstAut τ :=
  inst_lost_of_moved (by decide) (by decide) (by decide) lossInstAut (by decide)

/-- Two data, one unary form, the instance on datum `0`. -/
def gainInstR : RungRegime := ⟨2, [1], [(0, [0])], [], []⟩
/-- After admitting `(0, [1])` the swap is an automorphism. -/
def gainInstAut : Iso (addInst gainInstR (0, [1])) (addInst gainInstR (0, [1])) :=
  mkIso swap01, swap01, id, id

/-- Admitting `(0, [1])` gains the swap: no automorphism before agrees with it. -/
theorem inst_gain : ¬ ∃ σ : Iso gainInstR gainInstR, Agrees σ gainInstAut :=
  inst_gained_of_moved (by decide) (by decide) (by decide) gainInstAut (by decide)

/-- Two forms of arity one, no rule. -/
def lossRuleR : RungRegime := ⟨0, [1, 1], [], [], []⟩
/-- The swap of the two forms. -/
def lossRuleAut : Iso lossRuleR lossRuleR := mkIso id, id, swap01, swap01

/-- Admitting the rule on form `0` loses the form swap. -/
theorem rule_loss :
    ¬ ∃ τ : Iso (addRule lossRuleR 0) (addRule lossRuleR 0), Agrees lossRuleAut τ :=
  rule_lost_of_moved (by decide) (by decide) lossRuleAut (by decide)

/-- Two forms of arity one, the rule on form `0`. -/
def gainRuleR : RungRegime := ⟨0, [1, 1], [], [0], []⟩
/-- After admitting the rule on form `1` the form swap is an automorphism. -/
def gainRuleAut : Iso (addRule gainRuleR 1) (addRule gainRuleR 1) := mkIso id, id, swap01, swap01

/-- Admitting the rule on form `1` gains the form swap. -/
theorem rule_gain : ¬ ∃ σ : Iso gainRuleR gainRuleR, Agrees σ gainRuleAut :=
  rule_gained_of_moved (by decide) (by decide) gainRuleAut (by decide)

/-- Three data, no requirement. -/
def lossReqR : RungRegime := ⟨3, [], [], [], []⟩
/-- The exchange of data `1` and `2`. -/
def lossReqAut : Iso lossReqR lossReqR := mkIso swap12, swap12, id, id

/-- Imposing `(0, 1)` loses the exchange of `1` and `2`. -/
theorem req_loss :
    ¬ ∃ τ : Iso (addReq lossReqR (0, 1)) (addReq lossReqR (0, 1)), Agrees lossReqAut τ :=
  req_lost_of_moved (by decide) (by decide) (by decide) lossReqAut (by decide)

/-- Three data, the requirement `(0, 1)`. -/
def gainReqR : RungRegime := ⟨3, [], [], [], [(0, 1)]⟩
/-- After imposing `(1, 2)` the exchange of `0` and `2` is an automorphism. -/
def gainReqAut : Iso (addReq gainReqR (1, 2)) (addReq gainReqR (1, 2)) :=
  mkIso swap02, swap02, id, id

/-- Imposing `(1, 2)` gains the exchange of `0` and `2`. -/
theorem req_gain : ¬ ∃ σ : Iso gainReqR gainReqR, Agrees σ gainReqAut :=
  req_gained_of_moved (by decide) (by decide) (by decide) gainReqAut (by decide)

/-- Each adding kind has a well-formed regime and a new admitted element where an automorphism
is lost, and one where an automorphism is gained. "Lost": no automorphism after agrees with it
on the admitted data and forms. "Gained": it is an automorphism after that no automorphism
before agrees with. -/
theorem kinds_move_both_ways :
    (∃ (r : RungRegime) (e : Nat × List Nat) (σ : Iso r r), wf r ∧ e ∉ r.insts ∧
      e.1 < r.forms.length ∧ (∀ a ∈ e.2, a < r.data) ∧
      ¬ ∃ τ : Iso (addInst r e) (addInst r e), Agrees σ τ) ∧
    (∃ (r : RungRegime) (e : Nat × List Nat) (τ : Iso (addInst r e) (addInst r e)), wf r ∧
      e ∉ r.insts ∧ e.1 < r.forms.length ∧ (∀ a ∈ e.2, a < r.data) ∧
      ¬ ∃ σ : Iso r r, Agrees σ τ) ∧
    (∃ (r : RungRegime) (f : Nat) (σ : Iso r r), wf r ∧ f ∉ r.rules ∧ f < r.forms.length ∧
      ¬ ∃ τ : Iso (addRule r f) (addRule r f), Agrees σ τ) ∧
    (∃ (r : RungRegime) (f : Nat) (τ : Iso (addRule r f) (addRule r f)), wf r ∧
      f ∉ r.rules ∧ f < r.forms.length ∧ ¬ ∃ σ : Iso r r, Agrees σ τ) ∧
    (∃ (r : RungRegime) (q : Nat × Nat) (σ : Iso r r), wf r ∧ q ∉ r.reqs ∧ q.1 < q.2 ∧
      q.2 < r.data ∧ ¬ ∃ τ : Iso (addReq r q) (addReq r q), Agrees σ τ) ∧
    (∃ (r : RungRegime) (q : Nat × Nat) (τ : Iso (addReq r q) (addReq r q)), wf r ∧
      q ∉ r.reqs ∧ q.1 < q.2 ∧ q.2 < r.data ∧ ¬ ∃ σ : Iso r r, Agrees σ τ) :=
  ⟨⟨_, _, lossInstAut, by decide, by decide, by decide, by decide, inst_loss⟩,
   ⟨_, _, gainInstAut, by decide, by decide, by decide, by decide, inst_gain⟩,
   ⟨_, _, lossRuleAut, by decide, by decide, by decide, rule_loss⟩,
   ⟨_, _, gainRuleAut, by decide, by decide, by decide, rule_gain⟩,
   ⟨_, _, lossReqAut, by decide, by decide, by decide, by decide, req_loss⟩,
   ⟨_, _, gainReqAut, by decide, by decide, by decide, by decide, req_gain⟩⟩

/-- The meet theorems apply: on the loss regimes the identity automorphism fixes the new
element, survives into the regime after, and an automorphism after that fixes it descends. -/
theorem meets_applied :
    Survives (Iso.refl lossInstR (by decide)) (addInst lossInstR (0, [0])) ∧
    (∃ σ : Iso lossInstR lossInstR, SameMaps σ (Iso.refl (addInst lossInstR (0, [0])) (by decide))) ∧
    Survives (Iso.refl lossRuleR (by decide)) (addRule lossRuleR 0) ∧
    (∃ σ : Iso lossRuleR lossRuleR, SameMaps σ (Iso.refl (addRule lossRuleR 0) (by decide))) ∧
    Survives (Iso.refl lossReqR (by decide)) (addReq lossReqR (0, 1)) ∧
    (∃ σ : Iso lossReqR lossReqR, SameMaps σ (Iso.refl (addReq lossReqR (0, 1)) (by decide))) :=
  ⟨(inst_meet (by decide) (by decide) (by decide) _).2 (by decide),
   (inst_meet_after (by decide) (by decide) (by decide) (by decide) _).1 (by decide),
   (rule_meet (by decide) (by decide) _).2 (by decide),
   (rule_meet_after (by decide) (by decide) (by decide) _).1 (by decide),
   (req_meet (by decide) (by decide) (by decide) _).2 (by decide),
   (req_meet_after (by decide) (by decide) (by decide) (by decide) _).1 (by decide)⟩

/-! ## 8. Fixtures: each hypothesis is needed -/

/-- The element is already admitted, instances: `(0, [0])` is listed. -/
def oldInstR : RungRegime := ⟨2, [1], [(0, [0]), (0, [1])], [], []⟩
def oldInstAut : Iso oldInstR oldInstR := mkIso swap01, swap01, id, id
def oldInstAut2 : Iso (addInst oldInstR (0, [0])) (addInst oldInstR (0, [0])) :=
  mkIso swap01, swap01, id, id

/-- `inst_meet` and `inst_meet_after` need "not already admitted": adding the listed instance
changes nothing, so the swap survives and descends, and it does not fix the instance. -/
theorem inst_meet_needs_new :
    (0, [0]) ∈ oldInstR.insts ∧ wf oldInstR ∧ ¬ InstFixes oldInstAut (0, [0]) ∧
    Survives oldInstAut (addInst oldInstR (0, [0])) ∧
    ¬ InstFixes oldInstAut2 (0, [0]) ∧ ∃ σ : Iso oldInstR oldInstR, SameMaps σ oldInstAut2 :=
  ⟨by decide, by decide, by decide, ⟨oldInstAut2, rfl, rfl, rfl, rfl⟩, by decide,
   ⟨oldInstAut, rfl, rfl, rfl, rfl⟩⟩

/-- The rule on form `0` is already admitted. -/
def oldRuleR : RungRegime := ⟨0, [1, 1], [], [0, 1], []⟩
def oldRuleAut : Iso oldRuleR oldRuleR := mkIso id, id, swap01, swap01
def oldRuleAut2 : Iso (addRule oldRuleR 0) (addRule oldRuleR 0) := mkIso id, id, swap01, swap01

/-- `rule_meet` and `rule_meet_after` need "not already admitted". -/
theorem rule_meet_needs_new :
    0 ∈ oldRuleR.rules ∧ wf oldRuleR ∧ ¬ RuleFixes oldRuleAut 0 ∧
    Survives oldRuleAut (addRule oldRuleR 0) ∧
    ¬ RuleFixes oldRuleAut2 0 ∧ ∃ σ : Iso oldRuleR oldRuleR, SameMaps σ oldRuleAut2 :=
  ⟨by decide, by decide, by decide, ⟨oldRuleAut2, rfl, rfl, rfl, rfl⟩, by decide,
   ⟨oldRuleAut, rfl, rfl, rfl, rfl⟩⟩

/-- The requirement `(0, 1)` is already imposed. -/
def oldReqR : RungRegime := ⟨3, [], [], [], [(0, 1), (0, 2)]⟩
def oldReqAut : Iso oldReqR oldReqR := mkIso swap12, swap12, id, id
def oldReqAut2 : Iso (addReq oldReqR (0, 1)) (addReq oldReqR (0, 1)) :=
  mkIso swap12, swap12, id, id

/-- `req_meet` and `req_meet_after` need "not already admitted". -/
theorem req_meet_needs_new :
    (0, 1) ∈ oldReqR.reqs ∧ wf oldReqR ∧ ¬ ReqFixes oldReqAut (0, 1) ∧
    Survives oldReqAut (addReq oldReqR (0, 1)) ∧
    ¬ ReqFixes oldReqAut2 (0, 1) ∧ ∃ σ : Iso oldReqR oldReqR, SameMaps σ oldReqAut2 :=
  ⟨by decide, by decide, by decide, ⟨oldReqAut2, rfl, rfl, rfl, rfl⟩, by decide,
   ⟨oldReqAut, rfl, rfl, rfl, rfl⟩⟩

/-- Datum `5` is sent to `0`. -/
def fold50 (d : Nat) : Nat := if d = 5 then 0 else d
/-- Datum `5` is sent to `1`. -/
def fold51 (d : Nat) : Nat := if d = 5 then 1 else d
/-- Index `5` is sent to `6`. -/
def shift56 (d : Nat) : Nat := if d = 5 then 6 else d

/-- A regime with one datum and one instance; the instance `(0, [5])` names no admitted datum. -/
def okInstR : RungRegime := ⟨1, [1], [(0, [0])], [], []⟩
def okInstA : Iso okInstR okInstR := mkIso fold50, fold50, id, id
def okInstAτ : Iso (addInst okInstR (0, [5])) (addInst okInstR (0, [5])) :=
  mkIso fold50, fold50, id, id
def okInstB : Iso okInstR okInstR := mkIso id, shift56, id, id

/-- `inst_meet` and `inst_meet_after` need the admitted-arguments hypothesis: for the new
instance `(0, [5])`, one automorphism survives without fixing it, and one fixes it without
surviving. -/
theorem inst_meet_needs_ok :
    wf okInstR ∧ (0, [5]) ∉ okInstR.insts ∧ (0, [5]).1 < okInstR.forms.length ∧
    ¬ InstFixes okInstA (0, [5]) ∧ Survives okInstA (addInst okInstR (0, [5])) ∧
    InstFixes okInstB (0, [5]) ∧ ¬ Survives okInstB (addInst okInstR (0, [5])) := by
  refine ⟨by decide, by decide, by decide, by decide, ⟨okInstAτ, rfl, rfl, rfl, rfl⟩,
    by decide, ?_⟩
  rintro ⟨τ, _, hdi, _, hfi⟩
  have h := τ.insts_bwd (0, [5]) (by decide)
  rw [← hdi, ← hfi] at h
  exact absurd h (by decide)

/-- One form, the rule on it; the rule index `5` names no admitted form. -/
def okRuleR : RungRegime := ⟨0, [1], [], [0], []⟩
def okRuleA : Iso okRuleR okRuleR := mkIso id, id, fold50, fold50
def okRuleAτ : Iso (addRule okRuleR 5) (addRule okRuleR 5) := mkIso id, id, fold50, fold50
def okRuleB : Iso okRuleR okRuleR := mkIso id, id, id, shift56

/-- `rule_meet` and `rule_meet_after` need the admitted-form hypothesis. -/
theorem rule_meet_needs_ok :
    wf okRuleR ∧ 5 ∉ okRuleR.rules ∧ ¬ RuleFixes okRuleA 5 ∧
    Survives okRuleA (addRule okRuleR 5) ∧
    RuleFixes okRuleB 5 ∧ ¬ Survives okRuleB (addRule okRuleR 5) := by
  refine ⟨by decide, by decide, by decide, ⟨okRuleAτ, rfl, rfl, rfl, rfl⟩, by decide, ?_⟩
  rintro ⟨τ, _, _, _, hfi⟩
  have h := τ.rules_bwd 5 (by decide)
  rw [← hfi] at h
  exact absurd h (by decide)

/-- Two data, the requirement `(0, 1)`; the pair `(0, 5)` names a datum that is not admitted. -/
def okReqR : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩
def okReqA : Iso okReqR okReqR := mkIso fold51, fold51, id, id
def okReqAτ : Iso (addReq okReqR (0, 5)) (addReq okReqR (0, 5)) := mkIso fold51, fold51, id, id
def okReqB : Iso okReqR okReqR := mkIso id, shift56, id, id

/-- `req_meet` and `req_meet_after` need the admitted-data hypothesis. -/
theorem req_meet_needs_ok :
    wf okReqR ∧ (0, 5) ∉ okReqR.reqs ∧ (0, 5).1 < (0, 5).2 ∧
    ¬ ReqFixes okReqA (0, 5) ∧ Survives okReqA (addReq okReqR (0, 5)) ∧
    ReqFixes okReqB (0, 5) ∧ ¬ Survives okReqB (addReq okReqR (0, 5)) := by
  refine ⟨by decide, by decide, by decide, by decide, ⟨okReqAτ, rfl, rfl, rfl, rfl⟩,
    by decide, ?_⟩
  rintro ⟨τ, _, hdi, _, _⟩
  have h := τ.reqs_bwd (0, 5) (by decide)
  rw [← hdi] at h
  exact absurd h (by decide)

/-- A regime that is not well formed: the instance `(0, [5])` names a datum that is not
admitted. -/
def badInstR : RungRegime := ⟨1, [1], [(0, [5])], [], []⟩
def badInstτ : Iso (addInst badInstR (0, [0])) (addInst badInstR (0, [0])) :=
  mkIso fold50, id, id, id

/-- `inst_meet_after` needs `wf r`: here `τ` fixes the new instance and is the same maps as no
automorphism of `badInstR`. -/
theorem inst_after_needs_wf :
    ¬ wf badInstR ∧ (0, [0]) ∉ badInstR.insts ∧ InstFixes badInstτ (0, [0]) ∧
    ¬ ∃ σ : Iso badInstR badInstR, SameMaps σ badInstτ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, hd, _, hf, _⟩
  have h := σ.insts_fwd (0, [5]) (by decide)
  rw [hd, hf] at h
  exact absurd h (by decide)

/-- A regime that is not well formed: the rule index `5` names no admitted form. -/
def badRuleR : RungRegime := ⟨0, [1], [], [5], []⟩
def badRuleτ : Iso (addRule badRuleR 0) (addRule badRuleR 0) := mkIso id, id, fold50, id

/-- `rule_meet_after` needs `wf r`. -/
theorem rule_after_needs_wf :
    ¬ wf badRuleR ∧ 0 ∉ badRuleR.rules ∧ RuleFixes badRuleτ 0 ∧
    ¬ ∃ σ : Iso badRuleR badRuleR, SameMaps σ badRuleτ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, _, _, hf, _⟩
  have h := σ.rules_fwd 5 (by decide)
  rw [hf] at h
  exact absurd h (by decide)

/-- A regime that is not well formed: the requirement `(0, 5)` names a datum that is not
admitted. -/
def badReqR : RungRegime := ⟨2, [], [], [], [(0, 5)]⟩
def badReqτ : Iso (addReq badReqR (0, 1)) (addReq badReqR (0, 1)) := mkIso fold51, id, id, id

/-- `req_meet_after` needs `wf r`. -/
theorem req_after_needs_wf :
    ¬ wf badReqR ∧ (0, 1) ∉ badReqR.reqs ∧ ReqFixes badReqτ (0, 1) ∧
    ¬ ∃ σ : Iso badReqR badReqR, SameMaps σ badReqτ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, hd, _, _, _⟩
  have h := σ.reqs_fwd (0, 5) (by decide)
  rw [hd] at h
  exact absurd h (by decide)

/-- Two data and a form of arity two; the instance `(0, [0, 2])` names datum `2`, which is not
admitted, and the exchange of `0` and `1` sends `2` to `0`. -/
def liftDatumR : RungRegime := ⟨2, [2], [(0, [0, 2]), (0, [1, 0]), (0, [0, 1])], [], []⟩
/-- Exchange of `0` and `1`, with `2` sent to `0`. -/
def swapSend2 (d : Nat) : Nat := if d = 0 then 1 else if d = 1 then 0 else if d = 2 then 0 else d
def liftDatumAut : Iso liftDatumR liftDatumR := mkIso swapSend2, swapSend2, id, id

/-- `datum_lift` needs `wf r`: `liftDatumR` is not well formed, the step reaches the regime
with three data, and no automorphism there agrees with the exchange and fixes the new datum
`2`. -/
theorem datum_lift_needs_wf :
    ¬ wf liftDatumR ∧
    stepRung liftDatumR .admitDatum = some { liftDatumR with data := 3 } ∧
    ¬ ∃ τ : Iso { liftDatumR with data := 3 } { liftDatumR with data := 3 },
      Agrees liftDatumAut τ ∧ τ.dmap 2 = 2 ∧ τ.dinv 2 = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨τ, hag, h2, _⟩
  have e0 : τ.dmap 0 = 1 := by rw [← (hag.1 0 (by decide)).1]; decide
  have ef : τ.fmap 0 = 0 := by rw [← (hag.2 0 (by decide)).1]; decide
  have h : (τ.fmap 0, [τ.dmap 0, τ.dmap 2]) ∈ ({ liftDatumR with data := 3 } : RungRegime).insts :=
    τ.insts_fwd (0, [0, 2]) (by decide)
  rw [e0, h2, ef] at h
  exact absurd h (by decide)

/-- Two data and a form of arity one; the instances name forms `1` and `2`, which are not
admitted. The exchange of forms `1` and `2` is an automorphism. -/
def liftFormR : RungRegime := ⟨2, [1], [(1, [0]), (2, [1])], [], []⟩
def liftFormAut : Iso liftFormR liftFormR := mkIso swap01, swap01, swap12, swap12

/-- `form_lift` needs `wf r`: `liftFormR` is not well formed, the step reaches the regime with
two forms, and no automorphism there agrees with `liftFormAut` and fixes the new form `1`. -/
theorem form_lift_needs_wf :
    ¬ wf liftFormR ∧
    stepRung liftFormR (.admitForm 1) = some { liftFormR with forms := [1, 1] } ∧
    ¬ ∃ τ : Iso { liftFormR with forms := [1, 1] } { liftFormR with forms := [1, 1] },
      Agrees liftFormAut τ ∧ τ.fmap 1 = 1 ∧ τ.finv 1 = 1 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨τ, hag, h1, _⟩
  have e0 : τ.dmap 0 = 1 := by rw [← (hag.1 0 (by decide)).1]; decide
  have h : (τ.fmap 1, [τ.dmap 0]) ∈ ({ liftFormR with forms := [1, 1] } : RungRegime).insts :=
    τ.insts_fwd (1, [0]) (by decide)
  rw [h1, e0] at h
  exact absurd h (by decide)

/-- Datum fixture, requirement clause: the requirement `(0, 2)` has its second component
outside the admitted data, nothing else fails, and no extension fixes the new datum `2`. -/
def dqR : RungRegime := ⟨2, [], [], [], [(0, 2), (0, 1)]⟩
def dqAut : Iso dqR dqR := mkIso swapSend2, swapSend2, id, id

/-- `datum_lift` needs the requirement bound `q.2 < data`. -/
theorem datum_lift_needs_reqs2 :
    (∀ p ∈ dqR.insts, ∀ a ∈ p.2, a < dqR.data) ∧ (∀ q ∈ dqR.reqs, q.1 < dqR.data) ∧
    ¬ (∀ q ∈ dqR.reqs, q.2 < dqR.data) ∧
    stepRung dqR .admitDatum = some { dqR with data := 3 } ∧
    ¬ ∃ τ : Iso { dqR with data := 3 } { dqR with data := 3 },
      Agrees dqAut τ ∧ τ.dmap 2 = 2 ∧ τ.dinv 2 = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨τ, hag, h2, _⟩
  have e0 : τ.dmap 0 = 1 := by rw [← (hag.1 0 (by decide)).1]; decide
  have h : sortPair (τ.dmap 0, τ.dmap 2) ∈ ({ dqR with data := 3 } : RungRegime).reqs :=
    τ.reqs_fwd (0, 2) (by decide)
  rw [e0, h2] at h
  exact absurd h (by decide)

/-- Datum fixture, requirement clause: the requirement `(2, 0)` has its first component
outside the admitted data (it is also out of order), the second component is admitted. -/
def dq1R : RungRegime := ⟨2, [], [], [], [(2, 0), (0, 1)]⟩
def dq1Aut : Iso dq1R dq1R := mkIso swapSend2, swapSend2, id, id

/-- `datum_lift` needs the requirement bound `q.1 < data`. -/
theorem datum_lift_needs_reqs1 :
    ¬ (∀ q ∈ dq1R.reqs, q.1 < dq1R.data) ∧ (∀ q ∈ dq1R.reqs, q.2 < dq1R.data) ∧
    stepRung dq1R .admitDatum = some { dq1R with data := 3 } ∧
    ¬ ∃ τ : Iso { dq1R with data := 3 } { dq1R with data := 3 },
      Agrees dq1Aut τ ∧ τ.dmap 2 = 2 ∧ τ.dinv 2 = 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨τ, hag, h2, _⟩
  have e0 : τ.dmap 0 = 1 := by rw [← (hag.1 0 (by decide)).1]; decide
  have h : sortPair (τ.dmap 2, τ.dmap 0) ∈ ({ dq1R with data := 3 } : RungRegime).reqs :=
    τ.reqs_fwd (2, 0) (by decide)
  rw [e0, h2] at h
  exact absurd h (by decide)

/-- Only the form bound of the instance clause fails (the arity equation holds): the instance
`(5, [])` names form `5`. -/
def fbR : RungRegime := ⟨1, [1], [(5, [])], [], []⟩
def fbτ : Iso (addInst fbR (0, [])) (addInst fbR (0, [])) := mkIso id, id, fold50, id

/-- `inst_meet_after` needs the form bound of the instance clause. -/
theorem inst_after_needs_formlt :
    (∀ p ∈ fbR.insts, ∀ a ∈ p.2, a < fbR.data) ∧ ¬ (∀ p ∈ fbR.insts, p.1 < fbR.forms.length) ∧
    (0, ([] : List Nat)) ∉ fbR.insts ∧ (0, ([] : List Nat)).1 < fbR.forms.length ∧
    InstFixes fbτ (0, []) ∧ ¬ ∃ σ : Iso fbR fbR, SameMaps σ fbτ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, _, _, hf, _⟩
  have h := σ.insts_fwd (5, []) (by decide)
  have e : σ.fmap 5 = 0 := by rw [hf]; decide
  rw [e] at h
  have h' : ((0 : Nat), ([] : List Nat)) ∈ fbR.insts := h
  exact absurd h' (by decide)

/-- Only requirement sortedness fails (the second component is admitted). -/
def sdR : RungRegime := ⟨2, [], [], [], [(1, 0)]⟩
def sdτ : Iso (addReq sdR (0, 1)) (addReq sdR (0, 1)) := mkIso swap01, swap01, id, id

/-- `req_meet_after` needs `q.1 < q.2` for the listed requirements. -/
theorem req_after_needs_sorted :
    (∀ q ∈ sdR.reqs, q.2 < sdR.data) ∧ ¬ (∀ q ∈ sdR.reqs, q.1 < q.2) ∧
    (0, 1) ∉ sdR.reqs ∧ ReqFixes sdτ (0, 1) ∧ ¬ ∃ σ : Iso sdR sdR, SameMaps σ sdτ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨σ, hd, _, _, _⟩
  have h := σ.reqs_fwd (1, 0) (by decide)
  rw [hd] at h
  exact absurd h (by decide)

/-- The new instance `(5, [0])` has an admitted argument and a form index that is not admitted. -/
def hfR : RungRegime := ⟨1, [1], [(0, [0])], [], []⟩
def hfA : Iso hfR hfR := mkIso id, id, fold50, fold50
def hfAτ : Iso (addInst hfR (5, [0])) (addInst hfR (5, [0])) := mkIso id, id, fold50, fold50

/-- `inst_meet` needs the form bound `e.1 < forms.length` (this fixture covers the before side
only). -/
theorem inst_meet_needs_hf :
    (5, [0]) ∉ hfR.insts ∧ (∀ a ∈ (5, [0]).2, a < hfR.data) ∧
    ¬ ((5, [0]).1 < hfR.forms.length) ∧
    ¬ InstFixes hfA (5, [0]) ∧ Survives hfA (addInst hfR (5, [0])) :=
  ⟨by decide, by decide, by decide, by decide, ⟨hfAτ, rfl, rfl, rfl, rfl⟩⟩

/-- The new requirement `(1, 0)` is out of order, its larger component is admitted. -/
def sqR : RungRegime := ⟨2, [], [], [], [(0, 1)]⟩
def sqA : Iso sqR sqR := mkIso swap01, swap01, id, id
def sqAτ : Iso (addReq sqR (1, 0)) (addReq sqR (1, 0)) := mkIso swap01, swap01, id, id

/-- `req_meet` and `req_meet_after` need `q.1 < q.2`. -/
theorem req_meet_needs_sorted :
    wf sqR ∧ (1, 0) ∉ sqR.reqs ∧ ¬ ((1, 0).1 < (1, 0).2) ∧ ((1, 0).2 < sqR.data) ∧
    ¬ ReqFixes sqA (1, 0) ∧ Survives sqA (addReq sqR (1, 0)) ∧
    ¬ ReqFixes sqAτ (1, 0) ∧ ∃ σ : Iso sqR sqR, SameMaps σ sqAτ :=
  ⟨by decide, by decide, by decide, by decide, by decide, ⟨sqAτ, rfl, rfl, rfl, rfl⟩, by decide,
   ⟨sqA, rfl, rfl, rfl, rfl⟩⟩

end WitnessedDifference.RungAutomorphismMeet
