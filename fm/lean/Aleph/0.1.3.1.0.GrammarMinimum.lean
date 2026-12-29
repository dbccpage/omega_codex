import Aleph.«0.1.3.0.1.DerivationBasic»
import Aleph.«0.1.3.0.0.ExtensionMinimum»

/-!
# Challenge 3: minimality, non-uniqueness, and the tie family

AuthorityEffect: None.

All statements are relative to the declared candidate space (`Item` deltas)
and the declared cost measures: `mu1` = item count, `mu2` = item count then
new-form arity sum, lexicographically.

Note: the three previous R1 → R5 upward imports (`0.4.4.0.64.Inertia`,
`0.4.4.0.76.Mention`, `0.4.4.0.138.TransitionTransport`) have been removed;
the required lemmas live directly in `Aleph.«0.0.2.3.3.DerivationBasic»`.
-/

set_option autoImplicit false

namespace Derivation

/-- New-form arity sum: the second component of `mu2`. -/
abbrev aritySum := formAritySum

/-- Single-item deltas decompose. -/
theorem applyDelta_single (r : Regime) (a : Item) :
    applyDelta r [a] = applyItem r a := by
  unfold applyDelta
  cases h : applyItem r a <;> simp [List.foldlM, h]

/-- Two-item deltas decompose. -/
theorem applyDelta_pair (r : Regime) (a b : Item) :
    applyDelta r [a, b] =
      (applyItem r a).bind (fun r1 => applyItem r1 b) := by
  unfold applyDelta
  cases h : applyItem r a with
  | none => simp [List.foldlM, h]
  | some r1 => cases h2 : applyItem r1 b <;> simp [List.foldlM, h, h2]

/-! ## The surviving Challenge 3 regimes (reading L) -/

/-- Unary mark on datum 0. -/
def U0 : Regime := ⟨2, [1], [(0, [0])], [], [(0, 1)]⟩
/-- Unary mark on datum 1. -/
def U1 : Regime := ⟨2, [1], [(0, [1])], [], [(0, 1)]⟩
/-- Binary link. -/
def BL : Regime := ⟨2, [2], [(0, [0, 1])], [], [(0, 1)]⟩
/-- Binary self-loop. -/
def BD : Regime := ⟨2, [2], [(0, [0, 0])], [], [(0, 1)]⟩

theorem U0_separable : separable U0 0 1 :=
  ⟨⟨0, [none]⟩, by decide, by decide⟩

theorem U1_separable : separable U1 0 1 :=
  ⟨⟨0, [none]⟩, by decide, by decide⟩

theorem BL_separable : separable BL 0 1 :=
  ⟨⟨0, [none, some 1]⟩, by decide, by decide⟩

theorem BD_separable : separable BD 0 1 :=
  ⟨⟨0, [none, some 0]⟩, by decide, by decide⟩

/-! ## The candidate deltas and their validity -/

def deltaU0 : List Item := [.newForm 1, .newInst 0 [0]]
def deltaU1 : List Item := [.newForm 1, .newInst 0 [1]]
def deltaBL : List Item := [.newForm 2, .newInst 0 [0, 1]]
def deltaBD : List Item := [.newForm 2, .newInst 0 [0, 0]]

/-- Helper: a response to the single requirement of `R2L` is valid as soon
as it applies and separates the target. -/
theorem validResponse_R2L (δ : List Item) (s : Regime)
    (happ : applyDelta R2L δ = some s) (hsep : separable s 0 1) :
    validResponse R2L 0 1 δ := by
  refine ⟨s, happ, hsep, ?_⟩
  intro q hq
  have : q = (0, 1) := by
    cases hq with
    | head => rfl
    | tail _ h => cases h
  rw [this]
  exact hsep

theorem deltaU0_valid : validResponse R2L 0 1 deltaU0 :=
  validResponse_R2L _ U0 (by decide) U0_separable

theorem deltaU1_valid : validResponse R2L 0 1 deltaU1 :=
  validResponse_R2L _ U1 (by decide) U1_separable

theorem deltaBL_valid : validResponse R2L 0 1 deltaBL :=
  validResponse_R2L _ BL (by decide) BL_separable

theorem deltaBD_valid : validResponse R2L 0 1 deltaBD :=
  validResponse_R2L _ BD (by decide) BD_separable

/-- With raw indices the existing grammar can distinguish a registered
datum from one beyond the carrier. Registered requests exclude this case. -/
theorem validResponse_unregistered_control :
    validResponse R2L 0 2 deltaU0 ∧ ¬ 2 < R2L.data := by
  refine ⟨⟨U0, by decide, ⟨⟨0, [none]⟩, by decide, by decide⟩, ?_⟩, by decide⟩
  intro q hq
  have same : q = (0, 1) := by
    simpa [R2L] using hq
  rw [same]
  exact U0_separable

/-! ## No zero- or one-item delta suffices -/

/-- Dead-end helper: a regime with no instances cannot host a separation. -/
theorem no_insts_no_separation {s : Regime} {d d' : Nat}
    (hi : s.insts = []) (hsep : separable s d d') : False :=
  separable_not_collapsed hsep (collapsed_of_empty_insts s hi d d')

/-- Impossibility below cost 2 on any form-less, instance-less regime:
every delta of at most one item either fails to apply or leaves the
admitted instance set empty, and with no instances the target pair stays
collapsed. -/
theorem cost1_insufficient_general (r : Regime) (hforms : r.forms = [])
    (hinsts : r.insts = []) (i j : Nat) (δ : List Item)
    (hlen : δ.length ≤ 1) : ¬ validResponse r i j δ := by
  intro h
  cases h with
  | intro s hs =>
    have happ := hs.1
    have hsep := hs.2.1
    cases δ with
    | nil =>
        have hz : r = s := Option.some.inj happ
        subst hz
        exact no_insts_no_separation hinsts hsep
    | cons it rest =>
      cases rest with
      | cons b r2 => simp at hlen
      | nil =>
        rw [applyDelta_single] at happ
        cases it with
        | newDatum =>
            have hz := Option.some.inj happ
            subst hz
            refine no_insts_no_separation ?_ hsep
            exact hinsts
        | newForm a =>
            simp only [applyItem, Item.toEvent, stepE] at happ
            split at happ
            · have hz := Option.some.inj happ
              subst hz
              refine no_insts_no_separation ?_ hsep
              exact hinsts
            · cases happ
        | newInst f args =>
            simp only [applyItem, Item.toEvent, stepE] at happ
            rw [ite_eq_right (by simp [hforms])] at happ
            cases happ
        | newRuleAll f =>
            simp only [applyItem, Item.toEvent, stepE] at happ
            rw [ite_eq_right (by simp [hforms])] at happ
            cases happ

/-- Impossibility below cost 2 at Challenge 3, reading L. -/
theorem cost1_insufficient (δ : List Item) (hlen : δ.length ≤ 1) :
    ¬ validResponse R2L 0 1 δ :=
  cost1_insufficient_general R2L rfl rfl 0 1 δ hlen

/-- Impossibility below cost 2 at Challenge 3, reading F. -/
theorem cost1_insufficient_F (δ : List Item) (hlen : δ.length ≤ 1) :
    ¬ validResponse R2F 1 2 δ :=
  cost1_insufficient_general R2F rfl rfl 1 2 δ hlen

/-- Reading F existence: the unary mark on `<a>` is a valid two-item
response, so the minimum cost in reading F is also exactly two. -/
theorem deltaU0F_valid :
    validResponse R2F 1 2 [.newForm 1, .newInst 0 [1]] := by
  refine ⟨⟨3, [1], [(0, [1])], [], [(1, 2)]⟩, by decide, ?_, ?_⟩
  · exact ⟨⟨0, [none]⟩, by decide, by decide⟩
  · intro q hq
    have : q = (1, 2) := by
      cases hq with
      | head => rfl
      | tail _ h => cases h
    rw [this]
    exact ⟨⟨0, [none]⟩, by decide, by decide⟩

/-! ## The implemented isomorphism relation -/

def sortPair (p : Nat × Nat) : Nat × Nat :=
  if p.1 ≤ p.2 then p else (p.2, p.1)

/-- Isomorphism of regimes: bijections on datum and form indices (given by
two-sided inverses on the admitted ranges) preserving arities, instances,
rules, and requirements.  Mirrors `code/derivation/iso.py`; presentation
tokens are already absent from the Lean model. -/
structure Iso (r s : Regime) where
  dmap : Nat → Nat
  dinv : Nat → Nat
  fmap : Nat → Nat
  finv : Nat → Nat
  dmap_lt : ∀ d ∈ List.range r.data, dmap d < s.data
  dinv_lt : ∀ d ∈ List.range s.data, dinv d < r.data
  dinv_dmap : ∀ d ∈ List.range r.data, dinv (dmap d) = d
  dmap_dinv : ∀ d ∈ List.range s.data, dmap (dinv d) = d
  fmap_lt : ∀ f ∈ List.range r.forms.length, fmap f < s.forms.length
  finv_lt : ∀ f ∈ List.range s.forms.length, finv f < r.forms.length
  finv_fmap : ∀ f ∈ List.range r.forms.length, finv (fmap f) = f
  fmap_finv : ∀ f ∈ List.range s.forms.length, fmap (finv f) = f
  arity : ∀ f ∈ List.range r.forms.length,
      s.forms.getD (fmap f) 0 = r.forms.getD f 0
  insts_fwd : ∀ p ∈ r.insts, (fmap p.1, p.2.map dmap) ∈ s.insts
  insts_bwd : ∀ p ∈ s.insts, (finv p.1, p.2.map dinv) ∈ r.insts
  rules_fwd : ∀ f ∈ r.rules, fmap f ∈ s.rules
  rules_bwd : ∀ f ∈ s.rules, finv f ∈ r.rules
  reqs_fwd : ∀ q ∈ r.reqs, sortPair (dmap q.1, dmap q.2) ∈ s.reqs
  reqs_bwd : ∀ q ∈ s.reqs, sortPair (dinv q.1, dinv q.2) ∈ r.reqs

/-- Every regime with sorted requirement pairs is isomorphic to itself. -/
def isoRefl (r : Regime) (hreqs : ∀ q ∈ r.reqs, q.1 ≤ q.2) : Iso r r where
  dmap := id
  dinv := id
  fmap := id
  finv := id
  dmap_lt := fun d hd => List.mem_range.mp hd
  dinv_lt := fun d hd => List.mem_range.mp hd
  dinv_dmap := fun _ _ => rfl
  dmap_dinv := fun _ _ => rfl
  fmap_lt := fun f hf => List.mem_range.mp hf
  finv_lt := fun f hf => List.mem_range.mp hf
  finv_fmap := fun _ _ => rfl
  fmap_finv := fun _ _ => rfl
  arity := fun _ _ => rfl
  insts_fwd := fun p hp => by simpa [List.map_id] using hp
  insts_bwd := fun p hp => by simpa [List.map_id] using hp
  rules_fwd := fun _ hf => hf
  rules_bwd := fun _ hf => hf
  reqs_fwd := fun q hq => by
    simpa [sortPair, hreqs q hq] using hq
  reqs_bwd := fun q hq => by
    simpa [sortPair, hreqs q hq] using hq

/-- The swap of the two data. -/
def swap01 (d : Nat) : Nat :=
  if d = 0 then 1 else if d = 1 then 0 else d

/-- The two unary marks are isomorphic: the tie class is one class. -/
def isoU1U0 : Iso U1 U0 where
  dmap := swap01
  dinv := swap01
  fmap := id
  finv := id
  dmap_lt := by decide
  dinv_lt := by decide
  dinv_dmap := by decide
  dmap_dinv := by decide
  fmap_lt := by decide
  finv_lt := by decide
  finv_fmap := by decide
  fmap_finv := by decide
  arity := by decide
  insts_fwd := by decide
  insts_bwd := by decide
  rules_fwd := by decide
  rules_bwd := by decide
  reqs_fwd := by decide
  reqs_bwd := by decide

/-- Arity is an isomorphism invariant, so the unary mark and the binary
link are non-isomorphic tied minima. -/
theorem U0_not_iso_BL (iso : Iso U0 BL) : False := by
  have hlt := iso.fmap_lt 0 (by decide)
  have ha := iso.arity 0 (by decide)
  have h0 : iso.fmap 0 = 0 := by
    have h1 : iso.fmap 0 < 1 := by simpa [BL] using hlt
    omega
  rw [h0] at ha
  simp [U0, BL] at ha

theorem U0_not_iso_BD (iso : Iso U0 BD) : False := by
  have hlt := iso.fmap_lt 0 (by decide)
  have ha := iso.arity 0 (by decide)
  have h0 : iso.fmap 0 = 0 := by
    have h1 : iso.fmap 0 < 1 := by simpa [BD] using hlt
    omega
  rw [h0] at ha
  simp [U0, BD] at ha

/-- The self-loop is not the link: instance preservation would force the
datum bijection to collapse two data. -/
theorem BL_not_iso_BD (iso : Iso BL BD) : False := by
  have h := iso.insts_fwd (0, [0, 1]) (by decide)
  have h01 : iso.dmap 0 = 0 ∧ iso.dmap 1 = 0 := by
    simp [BD] at h
    exact ⟨h.2.1, h.2.2⟩
  have i0 := iso.dinv_dmap 0 (by decide)
  have i1 := iso.dinv_dmap 1 (by decide)
  rw [h01.1] at i0
  rw [h01.2] at i1
  omega

/-- Non-uniqueness of the minimum corrective augmentation under `mu1`:
two valid two-item responses whose results are non-isomorphic, while no
response of at most one item is valid. -/
theorem mu1_minimum_not_unique :
    validResponse R2L 0 1 deltaU0 ∧ validResponse R2L 0 1 deltaBL ∧
    deltaU0.length = 2 ∧ deltaBL.length = 2 ∧
    (∀ δ, δ.length ≤ 1 → ¬ validResponse R2L 0 1 δ) ∧
    applyDelta R2L deltaU0 = some U0 ∧
    applyDelta R2L deltaBL = some BL ∧
    (Iso U0 BL → False) :=
  ⟨deltaU0_valid, deltaBL_valid, rfl, rfl, cost1_insufficient,
   by decide, by decide, U0_not_iso_BL⟩

/-! ## The infinite tie family under `mu1` -/

/-- The `k`-ary mark: one `k`-ary form and one instance marking datum 1. -/
def markK (k : Nat) : Regime :=
  ⟨2, [k], [(0, List.replicate k 1)], [], [(0, 1)]⟩

def deltaK (k : Nat) : List Item :=
  [.newForm k, .newInst 0 (List.replicate k 1)]

theorem deltaK_applies (k : Nat) (hk : 1 ≤ k) :
    applyDelta R2L (deltaK k) = some (markK k) := by
  rw [show deltaK k = [Item.newForm k, Item.newInst 0 (List.replicate k 1)]
    from rfl]
  rw [applyDelta_pair]
  have h1 : applyItem R2L (.newForm k) =
      some ⟨2, [k], [], [], [(0, 1)]⟩ := by
    simp only [applyItem, Item.toEvent, stepE]
    rw [ite_eq_left hk]
    rfl
  rw [h1]
  show applyItem ⟨2, [k], [], [], [(0, 1)]⟩
      (.newInst 0 (List.replicate k 1)) = some (markK k)
  simp only [applyItem, Item.toEvent, stepE]
  rw [ite_eq_left]
  · rfl
  · refine ⟨by simp, by simp, ?_⟩
    intro x hx
    have hx1 : x = 1 := List.eq_of_mem_replicate hx
    subst hx1
    omega

theorem markK_separable (k : Nat) (hk : 1 ≤ k) :
    separable (markK k) 0 1 := by
  refine ⟨⟨0, List.replicate k none⟩,
    ⟨by simp [markK], by simp [markK],
     List.mem_replicate.mpr ⟨by omega, rfl⟩, ?_⟩, ?_⟩
  · intro s hs
    have : s = none := List.eq_of_mem_replicate hs
    rw [this]; trivial
  · intro hiff
    have hone : derivable (markK k) (plug ⟨0, List.replicate k none⟩ 1) := by
      simp [derivable, plug, markK, List.map_replicate]
    have hzero := hiff.mpr hone
    simp only [derivable, plug, markK, List.map_replicate] at hzero
    cases hzero with
    | inr h => cases h
    | inl h =>
      cases k with
      | zero => omega
      | succ n =>
        simp [List.replicate] at h

theorem deltaK_valid (k : Nat) (hk : 1 ≤ k) :
    validResponse R2L 0 1 (deltaK k) :=
  validResponse_R2L _ (markK k) (deltaK_applies k hk) (markK_separable k hk)

/-- Every member of the family has exactly two items. -/
theorem deltaK_length (k : Nat) : (deltaK k).length = 2 := rfl

/-- Distinct arities give non-isomorphic results: the `mu1` tie class is
infinite (one member for every arity `k ≥ 1`). -/
theorem markK_pairwise_noniso (j k : Nat) (hjk : j ≠ k)
    (iso : Iso (markK j) (markK k)) : False := by
  have hlt := iso.fmap_lt 0 (by simp [markK])
  have ha := iso.arity 0 (by simp [markK])
  have h0 : iso.fmap 0 = 0 := by
    simp [markK] at hlt
    omega
  rw [h0] at ha
  simp [markK] at ha
  exact hjk ha.symm


/-- The F-side unary mark on the first required datum: the target of
the uniqueness statement, and the regime `deltaU0F_valid` builds. -/
def U0F : Regime := ⟨3, [1], [(0, [1])], [], [(1, 2)]⟩

/-- The F-side unary mark on the second required datum. -/
def U2F : Regime := ⟨3, [1], [(0, [2])], [], [(1, 2)]⟩

/-- The swap of the two required data, fixing the genesis datum. -/
def swap12 (d : Nat) : Nat :=
  if d = 1 then 2 else if d = 2 then 1 else d

/-- The two required-datum marks are one isomorphism class. -/
def isoU2F_U0F : Iso U2F U0F where
  dmap := swap12
  dinv := swap12
  fmap := id
  finv := id
  dmap_lt := by decide
  dinv_lt := by decide
  dinv_dmap := by decide
  dmap_dinv := by decide
  fmap_lt := by decide
  finv_lt := by decide
  finv_fmap := by decide
  fmap_finv := by decide
  arity := by decide
  insts_fwd := by decide
  insts_bwd := by decide
  rules_fwd := by decide
  rules_bwd := by decide
  reqs_fwd := by decide
  reqs_bwd := by decide

/-- The genesis-datum mark separates nothing the requirement asks
about: its single instance mentions neither datum `1` nor datum `2`,
so the required pair stays collapsed.  This is the R3 mention lemma
doing exactly the work it was proved for. -/
theorem genesis_mark_not_separable :
    ¬ separable (⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ : Regime) 1 2 := by
  intro hsep
  have base : collapsed (⟨3, [1], [], [], [(1, 2)]⟩ : Regime) 1 2 :=
    collapsed_of_empty_insts _ rfl 1 2
  have hcol : collapsed (⟨3, [1], [(0, [0])], [], [(1, 2)]⟩ : Regime) 1 2 :=
    (collapsed_append_irrelevant ⟨3, [1], [], [], [(1, 2)]⟩
      [(0, [0])] 1 2 (by decide) (by decide)).mpr base
  exact separable_not_collapsed hsep hcol

/-- Every successful two-item response on an initially form-less and
instance-less regime first installs a positive-arity form and then one
instance. The comparison ranges over every item, including uniform rules. -/
theorem successful_pair_shape {r : Regime} (hf : r.forms = []) (hi : r.insts = [])
    {i j : Nat} {a b : Item} (valid : validResponse r i j [a, b]) :
    ∃ k args, a = .newForm k ∧ b = .newInst 0 args ∧ 1 ≤ k ∧ args.length = k ∧
      (∀ d ∈ args, d < r.data) ∧
      applyDelta r [a, b] = some {r with forms := [k], insts := [(0, args)]} := by
  obtain ⟨s, applied, splitPair, keeps⟩ := valid
  have steps := (applyDelta_pair r a b).symm.trans applied
  cases a with
  | newInst f args => simp [applyItem, Item.toEvent, stepE, hf] at steps
  | newRuleAll f => simp [applyItem, Item.toEvent, stepE, hf] at steps
  | newDatum =>
    let r₁ := {r with data := r.data + 1}
    have last : applyItem r₁ b = some s := steps
    have response : validResponse r₁ i j [b] :=
      ⟨s, (applyDelta_single r₁ b).trans last, splitPair, keeps⟩
    exact (cost1_insufficient_general r₁ hf hi i j [b] (by simp) response).elim
  | newForm k =>
    by_cases hk : 1 ≤ k
    · let r₁ := {r with forms := [k]}
      have first : applyItem r (.newForm k) = some r₁ := by simp [applyItem, Item.toEvent, stepE, hk, hf, r₁]
      rw [first] at steps
      have last : applyItem r₁ b = some s := steps
      have mustHaveInstance : s.insts ≠ [] := fun absent => no_insts_no_separation absent splitPair
      cases b with
      | newDatum =>
        have target := Option.some.inj last
        rw [← target] at mustHaveInstance
        exact (mustHaveInstance hi).elim
      | newForm k' =>
        simp only [applyItem, Item.toEvent, stepE] at last
        split at last
        · have target := Option.some.inj last
          rw [← target] at mustHaveInstance
          exact (mustHaveInstance hi).elim
        · cases last
      | newRuleAll f =>
        simp only [applyItem, Item.toEvent, stepE] at last
        split at last
        · have target := Option.some.inj last
          rw [← target] at mustHaveInstance
          exact (mustHaveInstance hi).elim
        · cases last
      | newInst f args =>
        simp only [applyItem, Item.toEvent, stepE] at last
        split at last
        · rename_i cond
          obtain ⟨formBound, arity, datumBounds⟩ := cond
          have zero : f = 0 := by change f < 1 at formBound; omega
          subst f
          have target := Option.some.inj last
          refine ⟨k, args, rfl, rfl, hk, arity, datumBounds, ?_⟩
          rw [applied, ← target]
          simp [r₁, hi]
        · cases last
    · simp [applyItem, Item.toEvent, stepE, hk] at steps

/-- At secondary cost at most one, a successful two-item response marks a
single registered datum with a unary form. -/
private theorem unary_response {r : Regime} (hf : r.forms = []) (hi : r.insts = [])
    {i j : Nat} {a b : Item} (valid : validResponse r i j [a, b])
    (arityBound : aritySum [a, b] ≤ 1) :
    ∃ d, d < r.data ∧ applyDelta r [a, b] = some {r with forms := [1], insts := [(0, [d])]} := by
  obtain ⟨k, args, rfl, rfl, positive, size, bounds, applied⟩ := successful_pair_shape hf hi valid
  simp [aritySum, formAritySum] at arityBound
  have one : k = 1 := by omega
  subst one
  match args, size with
  | [d], _ => exact ⟨d, bounds d (by simp), applied⟩

/-- Grammar-wide uniqueness on L at two items and arity sum at most one. -/
theorem mu2_unique (a b : Item) (hval : validResponse R2L 0 1 [a, b])
    (har : aritySum [a, b] ≤ 1) :
    ∃ s, applyDelta R2L [a, b] = some s ∧ Nonempty (Iso s U0) := by
  obtain ⟨d, bound, applied⟩ := unary_response (r := R2L) rfl rfl hval har
  change d < 2 at bound
  match d, bound with
  | 0, _ => exact ⟨U0, applied, ⟨isoRefl U0 (by decide)⟩⟩
  | 1, _ => exact ⟨U1, applied, ⟨isoU1U0⟩⟩

/-- The isomorphism of each minimizing F outcome fixes genesis index zero.
Marking only zero fails the demand. -/
theorem mu2_unique_F_anchored (a b : Item) (hval : validResponse R2F 1 2 [a, b])
    (har : aritySum [a, b] ≤ 1) :
    ∃ s, applyDelta R2F [a, b] = some s ∧ ∃ iso : Iso s U0F, iso.dmap 0 = 0 := by
  obtain ⟨d, bound, applied⟩ := unary_response (r := R2F) rfl rfl hval har
  change d < 3 at bound
  match d, bound with
  | 0, _ =>
    obtain ⟨s, step, separates, _⟩ := hval
    cases Option.some.inj (step.symm.trans applied)
    exact (genesis_mark_not_separable separates).elim
  | 1, _ => exact ⟨U0F, applied, isoRefl U0F (by decide), rfl⟩
  | 2, _ => exact ⟨U2F, applied, isoU2F_U0F, rfl⟩

theorem mu2_unique_F (a b : Item) (hval : validResponse R2F 1 2 [a, b])
    (har : aritySum [a, b] ≤ 1) :
    ∃ s, applyDelta R2F [a, b] = some s ∧ Nonempty (Iso s U0F) := by
  obtain ⟨s, applied, iso, _⟩ := mu2_unique_F_anchored a b hval har
  exact ⟨s, applied, ⟨iso⟩⟩

end Derivation

namespace Aleph.GrammarMinimum

open Aleph.ExtensionMinimum Derivation

/-- The full delta must execute. The target keeps every previous datum
at its original index, preserves registered requirements and separates the
specified pair. In particular the embedding on F fixes genesis at zero. -/
def task (source : Regime) (i j : Nat) : Task (List Item) Regime where
  applies δ result := applyDelta source δ = some result
  preserves result := source.data ≤ result.data ∧ ∀ q ∈ source.reqs, separable result q.1 q.2
  discharges result := separable result i j

theorem feasible_iff (source : Regime) (i j : Nat) (δ : List Item) :
    (task source i j).Feasible δ ↔ validResponse source i j δ := by
  constructor
  · rintro ⟨s, applied, kept, sep⟩
    exact ⟨s, applied, sep, kept.2⟩
  · rintro ⟨s, applied, sep, kept⟩
    exact ⟨s, applied, ⟨applyDelta_data_le applied, kept⟩, sep⟩

theorem item_lower {r : Regime} (hf : r.forms = []) (hi : r.insts = []) {i j : Nat}
    {δ : List Item} (h : (task r i j).Feasible δ) : 2 ≤ δ.length := by
  have valid := (feasible_iff r i j δ).mp h
  by_cases low : δ.length ≤ 1
  · exact (cost1_insufficient_general r hf hi i j δ low valid).elim
  · omega

def itemArityCost (δ : List Item) : Nat × Nat := (δ.length, aritySum δ)

/-- Longer lists lose on the primary price. At exactly two items, the
positive form arity yields the secondary bound. -/
theorem item_arity_lower {r : Regime} (hf : r.forms = []) (hi : r.insts = []) {i j : Nat}
    {δ : List Item} (h : (task r i j).Feasible δ) : lexCost.le (2, 1) (itemArityCost δ) := by
  have floor := item_lower hf hi h
  change 2 < δ.length ∨ (2 = δ.length ∧ 1 ≤ aritySum δ)
  by_cases longer : 2 < δ.length
  · exact Or.inl longer
  · have lengthTwo : δ.length = 2 := by omega
    refine Or.inr ⟨lengthTwo.symm, ?_⟩
    match δ, lengthTwo with
    | [a, b], _ =>
      obtain ⟨k, args, rfl, rfl, positive, _, _, _⟩ :=
        successful_pair_shape hf hi ((feasible_iff r i j _).mp h)
      simpa [aritySum, formAritySum] using positive

universe u

private def certificate {C : Type u} {r s : Regime} {i j : Nat} (δ : List Item)
    (applied : applyDelta r δ = some s) (valid : validResponse r i j δ)
    (order : CostOrder C) (price : List Item → C) (v : C) (paid : price δ = v)
    (lower : ∀ e, (task r i j).Feasible e → order.le v (price e)) :
    Attained (task r i j) order price v := by
  have obligations : (task r i j).preserves s ∧ (task r i j).discharges s := by
    obtain ⟨out, step, discharge, preserve⟩ := valid
    cases Option.some.inj (step.symm.trans applied)
    exact ⟨⟨applyDelta_data_le applied, preserve⟩, discharge⟩
  exact ⟨δ, s, applied, obligations.1, obligations.2, paid, lower⟩

def L_item_minimum : Attained (task R2L 0 1) natCost List.length 2 :=
  certificate (s := U0) deltaU0 (by decide) deltaU0_valid _ _ _ rfl
    (fun _ h => item_lower rfl rfl h)

def F_item_minimum : Attained (task R2F 1 2) natCost List.length 2 :=
  certificate (s := U0F) deltaU1 (by decide) deltaU0F_valid _ _ _ rfl
    (fun _ h => item_lower rfl rfl h)

def L_lex_minimum : Attained (task R2L 0 1) lexCost itemArityCost (2, 1) :=
  certificate (s := U0) deltaU0 (by decide) deltaU0_valid _ _ _ rfl
    (fun _ h => item_arity_lower rfl rfl h)

def F_lex_minimum : Attained (task R2F 1 2) lexCost itemArityCost (2, 1) :=
  certificate (s := U0F) deltaU1 (by decide) deltaU0F_valid _ _ _ rfl
    (fun _ h => item_arity_lower rfl rfl h)

/-- Any positive arity attains the L item minimum. The resulting regimes
are pairwise non-isomorphic at distinct arities by `markK_pairwise_noniso`. -/
def L_tied_minimum (k : Nat) (positive : 1 ≤ k) :
    Attained (task R2L 0 1) natCost List.length 2 :=
  certificate (deltaK k) (deltaK_applies k positive) (deltaK_valid k positive)
    _ _ _ (deltaK_length k) (fun _ h => item_lower rfl rfl h)

#print axioms Derivation.cost1_insufficient
#print axioms Derivation.cost1_insufficient_F
#print axioms Derivation.mu1_minimum_not_unique
#print axioms Derivation.markK_pairwise_noniso
#print axioms Derivation.genesis_mark_not_separable
#print axioms Derivation.mu2_unique
#print axioms Derivation.mu2_unique_F
#print axioms Derivation.mu2_unique_F_anchored
#print axioms L_item_minimum
#print axioms F_item_minimum
#print axioms L_lex_minimum
#print axioms F_lex_minimum
#print axioms L_tied_minimum

end Aleph.GrammarMinimum

/-! ## Public theorem axiom census -/

#print axioms Aleph.GrammarMinimum.feasible_iff
#print axioms Aleph.GrammarMinimum.item_arity_lower
#print axioms Aleph.GrammarMinimum.item_lower
#print axioms Derivation.BD_separable
#print axioms Derivation.BL_not_iso_BD
#print axioms Derivation.BL_separable
#print axioms Derivation.U0_not_iso_BD
#print axioms Derivation.U0_not_iso_BL
#print axioms Derivation.U0_separable
#print axioms Derivation.U1_separable
#print axioms Derivation.applyDelta_pair
#print axioms Derivation.applyDelta_single
#print axioms Derivation.cost1_insufficient
#print axioms Derivation.cost1_insufficient_F
#print axioms Derivation.cost1_insufficient_general
#print axioms Derivation.deltaBD_valid
#print axioms Derivation.deltaBL_valid
#print axioms Derivation.deltaK_applies
#print axioms Derivation.deltaK_length
#print axioms Derivation.deltaK_valid
#print axioms Derivation.deltaU0F_valid
#print axioms Derivation.deltaU0_valid
#print axioms Derivation.deltaU1_valid
#print axioms Derivation.genesis_mark_not_separable
#print axioms Derivation.markK_pairwise_noniso
#print axioms Derivation.markK_separable
#print axioms Derivation.mu1_minimum_not_unique
#print axioms Derivation.mu2_unique
#print axioms Derivation.mu2_unique_F
#print axioms Derivation.no_insts_no_separation
#print axioms Derivation.successful_pair_shape
#print axioms Derivation.validResponse_R2L
#print axioms Derivation.validResponse_unregistered_control
