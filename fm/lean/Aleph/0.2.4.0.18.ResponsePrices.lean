import Derivation.MinimalityF
import Derivation.RuleBridge
import Derivation.Rounds

/-!
# Aleph.«0.2.4.0.18.ResponsePrices»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/ResponsePrices.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.1.3.0.1.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-! Costs of preserving every standing requirement while separating one supplied
pair. The comparison ranges over the sealed four-constructor item grammar. -/

namespace OmegaCodexEschaton.ResponsePrices
open Derivation

/-- With no forms or instances, a successful zero-arity-sum delta leaves both stores empty. -/
theorem zero_arity_stores {δ : List Item} {r s : Regime} (hf : r.forms = [])
    (hi : r.insts = []) (hz : aritySum δ = 0) (ha : applyDelta r δ = some s) :
    s.forms = [] ∧ s.insts = [] := by
  induction δ generalizing r with
  | nil =>
    have he : r = s := Option.some.inj ha
    exact he ▸ ⟨hf, hi⟩
  | cons a rest ih =>
    change (applyItem r a >>= fun t => applyDelta t rest) = some s at ha
    cases a with
    | newDatum =>
      exact ih (r := {r with data := r.data + 1}) hf hi hz ha
    | newForm k =>
      change k + aritySum rest = 0 at hz
      have hk : k = 0 := by omega
      subst k
      simp [applyItem, Item.toEvent, stepE] at ha
    | newInst f args => simp [applyItem, Item.toEvent, stepE, hf] at ha
    | newRuleAll f => simp [applyItem, Item.toEvent, stepE, hf] at ha

/-- For any target in a form-less, instance-less seed, all valid finite item lists
pay at least two items and one unit of new-form arity, component by component. -/
theorem price_floor {r : Regime} {i j : Nat} {δ : List Item}
    (hf : r.forms = []) (hi : r.insts = []) (hv : validResponse r i j δ) :
    2 ≤ δ.length ∧ 1 ≤ aritySum δ := by
  constructor
  · by_cases h : δ.length ≤ 1
    · exact False.elim (cost1_insufficient_general r hf hi i j δ h hv)
    · omega
  · obtain ⟨s, ha, hs, _⟩ := hv
    by_cases hz : aritySum δ = 0
    · exact False.elim (no_insts_no_separation (zero_arity_stores hf hi hz ha).2 hs)
    · omega

/-- Explicit witnesses attain both bounds for L's (0,1) and F's (1,2). -/
theorem both_attain :
    validResponse R2L 0 1 deltaU0 ∧ validResponse R2F 1 2 (deltaK 1) ∧
    (deltaU0.length, aritySum deltaU0) = (2, 1) ∧
    ((deltaK 1).length, aritySum (deltaK 1)) = (2, 1) :=
  ⟨deltaU0_valid, deltaU0F_valid, rfl, rfl⟩

/-- L has a different output isomorphism class for each positive arity
at the least item count. The arity bill recovers the family parameter. -/
theorem item_ties (k : Nat) (hk : 1 ≤ k) :
    validResponse R2L 0 1 (deltaK k) ∧ applyDelta R2L (deltaK k) = some (markK k) ∧
    ((deltaK k).length, aritySum (deltaK k)) = (2, k) ∧
    ∀ j, j ≠ k → ¬ Nonempty (Iso (markK j) (markK k)) := by
  refine ⟨deltaK_valid k hk, deltaK_applies k hk, ?_, ?_⟩
  · simp [deltaK, aritySum]
  · rintro j h ⟨iso⟩
    exact markK_pairwise_noniso j k h iso

/-- Classification at the attained componentwise floor, over all finite deltas. -/
theorem minimum_classes (δ : List Item) (hn : δ.length = 2) (hp : aritySum δ = 1) :
    (validResponse R2L 0 1 δ →
      ∃ s, applyDelta R2L δ = some s ∧ Nonempty (Iso s U0)) ∧
    (validResponse R2F 1 2 δ →
      ∃ s, applyDelta R2F δ = some s ∧ Nonempty (Iso s U0F)) := by
  match δ, hn with
  | [a, b], _ =>
    exact ⟨fun h => mu2_unique a b h (Nat.le_of_eq hp),
      fun h => mu2_unique_F a b h (Nat.le_of_eq hp)⟩

/-- F has a third unary placement outside the demanded pair. -/
theorem outside_fails :
    ¬ validResponse R2F 1 2 [.newForm 1, .newInst 0 [0]] := by
  rintro ⟨s, ha, hs, _⟩
  have hout : applyDelta R2F [.newForm 1, .newInst 0 [0]] =
      some (⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ : Regime) := by decide
  rw [hout] at ha
  have he := Option.some.inj ha
  subst s
  exact genesis_mark_not_separable hs

/-- Dropping all rule items saves at least one item at equal arity bill. -/
theorem cheaper_without_rules {r : Regime} {i j f : Nat} {δ : List Item}
    (hv : validResponse r i j δ) (hr : Item.newRuleAll f ∈ δ) :
    validResponse r i j (dropRules δ) ∧ (dropRules δ).length < δ.length ∧
    aritySum (dropRules δ) = aritySum δ :=
  rule_item_never_minimal hr hv

/-- A two-item repair exists for each supplied, distinct, in-range pair when
the old requirements are separated and the regime is well formed. -/
theorem fresh_response (r : Regime) (hw : r.wf) {i j : Nat}
    (hi : i < r.data) (hj : j < r.data) (hne : i ≠ j)
    (hold : ∀ q ∈ r.reqs, separable r q.1 q.2) :
    validResponse r i j [.newForm 1, .newInst r.forms.length [j]] :=
  mark_progress r hw i j hi hj hne hold

/-- Each closed round consumes an unused unordered pair on a fixed datum set. -/
theorem closed_capacity {r t : Regime} {rs : List Round} (h : ClosedRun r rs t)
    (hn : r.reqs.Nodup) (hw : ∀ q ∈ r.reqs, q.1 < q.2 ∧ q.2 < r.data) :
    2 * (r.reqs.length + rs.length) ≤ r.data * (r.data - 1) :=
  closedRun_round_bound h hn hw

end OmegaCodexEschaton.ResponsePrices

#print axioms OmegaCodexEschaton.ResponsePrices.zero_arity_stores
#print axioms OmegaCodexEschaton.ResponsePrices.price_floor
#print axioms OmegaCodexEschaton.ResponsePrices.both_attain
#print axioms OmegaCodexEschaton.ResponsePrices.item_ties
#print axioms OmegaCodexEschaton.ResponsePrices.minimum_classes
#print axioms OmegaCodexEschaton.ResponsePrices.outside_fails
#print axioms OmegaCodexEschaton.ResponsePrices.cheaper_without_rules
#print axioms OmegaCodexEschaton.ResponsePrices.fresh_response
#print axioms OmegaCodexEschaton.ResponsePrices.closed_capacity
