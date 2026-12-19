import One.«1.5.FaithfulNormalization»
import One.«3.0.RepairBoundaries»
import One.«3.1.NormalFormCountermodels»

set_option autoImplicit false

/-!
# PR #1509 adversarial regression controls

AuthorityEffect: None. These controls do not restate the audited theorems
as their own evidence: each item instantiates on concrete tables/states,
checks executable values with `#guard`/`decide`, and proves the negation
of the natural false strengthening (totality, uniqueness, clause-dropping,
receipt-carries-authority, …). Where a control is only a projection or an
`rfl`, the comment says so; those are the merely-definitional items.

Compile (Lean 4.33.0, against the staged package mirror):
  lake env lean One/DifferentialAudit/RegressionControls.lean
-/

namespace ClosureControls

open One.FaithfulNormalization
open One.DifferentialAudit

/-! ## 1. Empty demand family: constant-demand kernel, not total

False strengthening refuted: empty family normalizes to the total
relation. Boundary flip: with constant label/report and all transitions
disabled the same empty family IS total, so non-totality is carried by
the label term, not by emptiness itself. -/

theorem empty_family_not_total :
    ¬ Mergeable labelTable (jointList ([] : List (Fin 2 → Nat))) 0 1 :=
  mergeable_empty_family_not_total

theorem empty_het_family_not_total :
    ¬ Mergeable labelTable (HetDemands.jointDemand .nil) 0 1 := by
  rw [mergeable_hetFamily]
  exact fun h => mergeable_const_not_total h.1

/-- All-disabled, constant label: empty family merges (total on Fin 2). -/
def inertTable : FutureTable (Fin 2) (Fin 1) Unit :=
  ⟨fun _ => (), fun _ _ => none, fun _ i => if i = 0 then 1 / 3 else 100⟩

theorem empty_family_total_when_inert :
    Mergeable inertTable (jointList ([] : List (Fin 2 → Nat))) 0 1 := by
  rw [mergeable_family_empty]
  exact constant_obs_all_disabled_mergeable inertTable (fun _ => ())
    (fun _ _ => rfl) (fun _ _ => rfl) 0 1

/-- The joint demand of the empty family has total kernel; the gap
between kernel-totality and mergeability is exactly stability/label. -/
theorem empty_family_kernel_total_but_not_mergeable :
    jointList ([] : List (Fin 2 → Nat)) 0 =
      jointList ([] : List (Fin 2 → Nat)) 1 ∧
    ¬ Mergeable labelTable (jointList ([] : List (Fin 2 → Nat))) 0 1 :=
  ⟨rfl, mergeable_empty_family_not_total⟩

/-! ## 2. Empty alphabet

Stage gap found: `empty_alphabet_futureReport_eq_iff` is stated for
alphabet `Empty`, while extraction/`labelTable` use `Fin 0`. The two
empty alphabets are not defeq, so the staged theorem does not apply to
`labelTable`. The `Fin 0` form is proved here directly (no
`futureReport_faithful`, hence no Classical.choice detour). -/

theorem empty_alphabet_fin0_futureReport_eq_iff {X L W : Type}
    (T : FutureTable X (Fin 0) L) (q : X → W) (x y : X) :
    futureReport T q x = futureReport T q y ↔
      T.label x = T.label y ∧ q x = q y := by
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h, ?_⟩
    have hprof := congrFun (congrArg Prod.fst (congrArg Prod.snd h)) []
    simpa [futureReport, profile, runWord] using congrArg Prod.fst hprof
  · rintro ⟨hlabel, hq⟩
    have hword : ∀ w : List (Fin 0), w = [] := by
      intro w
      cases w with
      | nil => rfl
      | cons a _ => exact a.elim0
    refine Prod.ext hlabel (Prod.ext ?_ ?_) <;>
      funext w <;> rw [hword w] <;>
      simp [futureReport, profile, labelProfile, runWord, wordCost,
        hlabel, hq]

-- Label-only separation is invisible to extraction at every depth,
-- but visible to the future report (label component). Adversarial pair.
#guard extractSep labelTable (fun _ => ()) 0 1 5 == none
#guard extractSep labelTable (fun i => i.val) 0 1 0 == some []

theorem label_only_futureReport_separates :
    futureReport labelTable (fun _ => ()) 0 ≠
      futureReport labelTable (fun _ => ()) 1 := by
  intro h
  rw [empty_alphabet_fin0_futureReport_eq_iff] at h
  simp [labelTable] at h

/-! ## 3. All-disabled: stored costs inert, label still separates,
one enabled side breaks it. -/

theorem all_disabled_costs_inert_mergeable :
    Mergeable inertTable (fun _ => ()) 0 1 :=
  constant_obs_all_disabled_mergeable inertTable (fun _ => ())
    (fun _ _ => rfl) (fun _ _ => rfl) 0 1

/-- Same inert shape, differing labels: not mergeable. All-disabled
does not collapse the label term. -/
def inertLabelTable : FutureTable (Fin 2) (Fin 1) Nat :=
  ⟨fun i => i.val, fun _ _ => none, fun _ _ => 7⟩

theorem all_disabled_label_still_separates :
    ¬ Mergeable inertLabelTable (fun _ => ()) 0 1 :=
  label_separation_not_mergeable inertLabelTable (fun _ => ()) (by decide)

-- Enabling exactly one side separates at length 1 (refusal readout).
#guard extractSep refusalTable (fun _ => ()) 0 1 1 == some [0]
#guard extractSep disabledCostTable (fun _ => ()) 0 1 4 == none
#guard profile inertTable (fun _ => ()) 0 [0] == (none, none)
#guard profile inertTable (fun _ => ()) 1 [0, 0] == (none, none)

/-! ## 4. Heterogeneous demands: codomains Bool/Nat/String, no Nat
encoding. One separating member blocks the joint; the constant members
do not rescue it. -/

def hetFamily : HetDemands (Fin 2) :=
  .cons (fun i => i.val == 0)
    (.cons (fun _ => (7 : Nat)) (.cons (fun _ => "same") .nil))

theorem het_joint_values :
    hetFamily.jointDemand 0 =
      ((true, 7, "same", ()) : Bool × Nat × String × Unit) ∧
    hetFamily.jointDemand 1 =
      ((false, 7, "same", ()) : Bool × Nat × String × Unit) := ⟨rfl, rfl⟩

theorem het_one_separator_blocks_joint :
    ¬ Mergeable inertTable hetFamily.jointDemand 0 1 := by
  rw [mergeable_hetFamily]
  intro h
  have hmem : HetMem (fun i : Fin 2 => i.val == 0) hetFamily :=
    HetMem.head
  have hbool := h.2 Bool (fun i => i.val == 0) hmem
  exact absurd (mergeable_subset_kernel inertTable _ hbool) (by decide)

theorem het_constant_family_merges :
    Mergeable inertTable
      (HetDemands.jointDemand
        (.cons (fun _ => (7 : Nat)) (.cons (fun _ => "same") .nil))) 0 1 := by
  rw [mergeable_hetFamily_cons]
  intro W p hm
  cases hm with
  | head =>
    exact constant_obs_all_disabled_mergeable inertTable (fun _ => (7 : Nat))
      (fun _ _ => rfl) (fun _ _ => rfl) 0 1
  | tail hm =>
    cases hm with
    | head =>
      exact constant_obs_all_disabled_mergeable inertTable
        (fun _ => "same") (fun _ _ => rfl) (fun _ _ => rfl) 0 1
    | tail hm => cases hm

/-! ## 5. Shortest separating word: minimality is not uniqueness,
and depth below the minimum extracts nothing. -/

/-- Two actions, each separating at length 1 by refusal on opposite
sides: two shortest words, extraction returns one of them. -/
def twoShortestTable : FutureTable (Fin 2) (Fin 2) Unit :=
  ⟨fun _ => (),
   fun a i => if a = i then some i else none,
   fun _ _ => 1⟩

#guard extractSep twoShortestTable (fun _ => ()) 0 1 0 == none
#guard (extractSep twoShortestTable (fun _ => ()) 0 1 3).map List.length
  == some 1

theorem two_shortest_words_both_separate :
    profile twoShortestTable (fun _ => ()) 0 [0] ≠
      profile twoShortestTable (fun _ => ()) 1 [0] ∧
    profile twoShortestTable (fun _ => ()) 0 [1] ≠
      profile twoShortestTable (fun _ => ()) 1 [1] := by
  decide +kernel

theorem shortest_not_unique :
    ∃ w v : List (Fin 2), w ≠ v ∧ w.length = 1 ∧ v.length = 1 ∧
      profile twoShortestTable (fun _ => ()) 0 w ≠
        profile twoShortestTable (fun _ => ()) 1 w ∧
      profile twoShortestTable (fun _ => ()) 0 v ≠
        profile twoShortestTable (fun _ => ()) 1 v :=
  ⟨[0], [1], by decide, rfl, rfl,
   two_shortest_words_both_separate.1, two_shortest_words_both_separate.2⟩

/-! ## 6. Countdown sharpness, concrete depths; degenerate m = 1, 2.
`countdown_sharp` needs `2 ≤ m`; at m = 1 the "top pair" is one state
and nothing separates. -/

#guard extractSep (countdown 5) (fun _ => ()) 3 4 4
  == some [0, 0, 0, 0]
#guard extractSep (countdown 5) (fun _ => ()) 3 4 3 == none
#guard extractSep (countdown 2) (fun _ => ()) 0 1 1 == some [0]
#guard extractSep (countdown 2) (fun _ => ()) 0 1 0 == none
#guard extractSep (countdown 1) (fun _ => ()) 0 0 3 == none
#guard classCount (fun _ : Fin 5 => ()) == 1
#guard classCount (fun i : Fin 5 => i.val % 2) == 2

theorem countdown_m1_no_separation (w : List (Fin 1)) :
    profile (countdown 1) (fun _ => ()) 0 w =
      profile (countdown 1) (fun _ => ()) 0 w := rfl

/-! ## 7. Incomparable maximal separating equivalences.
Adversarial additions: equality is admissible but NOT maximal (it is
strictly below sepA), and the join (transitive closure of the union)
identifies the separated pair, so no admissible common upper bound. -/

theorem eq_not_maximal :
    ¬ SepMaximal (fun x y : Tri => x = y) := by
  intro hmax
  have hle : SepLe (fun x y : Tri => x = y) sepA :=
    fun x y hxy => hxy ▸ sepA_equiv.refl x
  have hback := hmax.2 sepA sepA_admissible hle
  have : Tri.t0 = Tri.t2 := hback Tri.t0 Tri.t2 (by simp [sepA])
  cases this

theorem maximal_pair_controls :
    SepMaximal sepA ∧ SepMaximal sepB ∧
    ¬ SepLe sepA sepB ∧ ¬ SepLe sepB sepA ∧
    ¬ ∃ S, SepGreatest S :=
  ⟨sepA_isMaximal, sepB_isMaximal,
   fun h => sep_incomparable.1 h, fun h => sep_incomparable.2 h,
   sep_no_greatest_element⟩

/-! ## 8. Unrestricted reachability collapse: exact boundary.
Collapse reaches illegal states too; the only failure is
nonempty → empty, and target WF is load-bearing. -/

theorem collapse_reaches_illegal :
    RewriteReach ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ ∧
    ¬ (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).Legal :=
  ⟨rewrite_constructors_each_necessary.2.2.2.1,
   fun hL => hL _ List.mem_cons_self rfl⟩

theorem collapse_boundary :
    RewriteReach obstructed ⟨1, []⟩ ∧
    RewriteReach ⟨0, []⟩ obstructed ∧
    ¬ RewriteReach ⟨1, []⟩ ⟨0, []⟩ ∧
    ¬ RewriteReach ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 5⟩]⟩ :=
  ⟨obstruction_lost_with_removal.1,
   (unrestricted_reach_iff (G := ⟨0, []⟩) (H := obstructed)
     (fun a ha => (List.not_mem_nil ha).elim)
     (by intro a ha
         have : a = ⟨Rel.r, 0, 1⟩ := by simpa [obstructed] using ha
         rw [this]; decide)).mpr (fun h => absurd h (by decide)),
   fun h => by
     have := nonempty_never_reaches_empty h (by decide)
     simp at this,
   target_wf_necessary.2.2⟩

/-- Refused reachability from a legal state never reaches an illegal
one: the persistence side of the same boundary. -/
theorem refused_never_illegal {H : St}
    (h : RefusedReach obstructed H) : H.Legal :=
  refusedReach_legal h obstruction_lost_with_removal.2.2

/-! ## 9. Necessity of both persistence clauses, and the scope fence.
Each clause alone admits a non-refused rewrite step satisfying the
other clause. Maximality is scoped to legal sources: from an illegal
source a step can satisfy both clauses and still not be refused.
The WF hypothesis in `persistenceStep_maximal` is named `_hG`
(unused); the legal-only form is proved here to show WF is inessential
to the statement, not merely unused in one proof. -/

theorem count_clause_alone_insufficient :
    RewriteStep countFixture (countFixture.remove ⟨Rel.r, 0, 1⟩) ∧
    (countFixture.Legal →
      (countFixture.remove ⟨Rel.r, 0, 1⟩).Legal) ∧
    ¬ RefusedStep countFixture (countFixture.remove ⟨Rel.r, 0, 1⟩) :=
  ⟨count_clause_necessary.1, count_clause_necessary.2.1,
   fun h => count_clause_necessary.2.2.1 (refusedStep_clauses h).2⟩

theorem legal_clause_alone_insufficient :
    RewriteStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ ∧
    (⟨1, []⟩ : St).A.length ≤ (⟨1, [⟨Rel.r, 0, 0⟩]⟩ : St).A.length ∧
    ¬ RefusedStep ⟨1, []⟩ ⟨1, [⟨Rel.r, 0, 0⟩]⟩ :=
  legal_clause_necessary

theorem illegal_source_breaks_maximality :
    ∃ G H : St, ¬ G.Legal ∧ RewriteStep G H ∧
      PersistenceClauses G H ∧ ¬ RefusedStep G H := by
  refine ⟨⟨1, [⟨Rel.r, 0, 0⟩]⟩, ⟨1, [⟨Rel.r, 0, 0⟩, ⟨Rel.r, 0, 0⟩]⟩,
    fun hL => hL _ List.mem_cons_self rfl,
    RewriteStep.add _ _ (by decide) (by decide),
    ⟨by decide, fun hL => absurd hL
      (fun hL' => hL' _ List.mem_cons_self rfl)⟩, ?_⟩
  intro h
  cases h with
  | add a _ _ hxy => exact hxy rfl

theorem persistenceStep_maximal_noWF {G H : St} (hL : G.Legal)
    (h : RewriteStep G H) (hc : PersistenceClauses G H) :
    RefusedStep G H := by
  cases h with
  | addTerm => exact RefusedStep.addTerm G
  | add a hx hy =>
    have hH := hc.2 hL
    exact RefusedStep.add G a hx hy (hH a List.mem_cons_self)
  | remove a ha =>
    have hlen := remove_length ha
    have hc1 := hc.1
    omega
  | identify x y hx hy hxy =>
    have hH : (G.identify x y).Legal := hc.2 hL
    have hno := ((identify_legal_iff hxy).mp hH).2
    exact RefusedStep.identify G x y hx hy hxy
      (fun a ha => (hno a ha).1) (fun a ha => (hno a ha).2)

/-! ## 10. Zero budget vs exhaustion. `search` is a definitional toy:
fuel magnitude above zero is ignored, and zero budget is `pending`
even on the empty candidate list. The substantive content is
`RepairExhausted` being algebra-relative and refuted by one witness. -/

#guard search 0 [] == SearchOutcome.pending
#guard search 0 [true] == SearchOutcome.pending
#guard search 1 [] == SearchOutcome.noneInList
#guard search 100 [false] == SearchOutcome.noneInList
#guard search 100 [true] == SearchOutcome.found

theorem budget_controls :
    search 0 [true] = .pending ∧
    ¬ RepairExhausted fullBoolAlgebra (fun b : Bool => b) ∧
    RepairExhausted constOnlyAlgebra (fun b : Bool => b) :=
  ⟨rfl, budget_and_list_not_exhaustion.2.2.1,
   exhaustion_algebra_relative.1⟩

/-! ## 11. Receipt vs authority. Adversarial finding: the receipt and
refusal TYPES do not exclude a claimed effect — `SelfReceipt` and
`TypedRefusal` both admit `effect = .claimed`. `receipt_never_authority`
shows only that `claimed = true` does not prove `False`; no gate in
this package rejects a claimed-effect receipt. `gate_no_false_acceptance`
is a projection of the supplied soundness field (definitional). -/

theorem receipt_can_claim_authority :
    ∃ r : SelfReceipt, r.claimed = true ∧
      r.effect = One.AuthorityEffect.claimed :=
  ⟨⟨true, .claimed⟩, rfl, rfl⟩

theorem typed_refusal_can_claim_authority :
    ∃ r : TypedRefusal (fun _ : Bool => false) (fun b : Bool => b)
        false true,
      r.effect = One.AuthorityEffect.claimed :=
  ⟨⟨obstructionBool, 0, .claimed⟩, rfl⟩

theorem receipt_controls :
    (∃ r : SelfReceipt, r.claimed = true ∧
      r.effect = One.AuthorityEffect.none ∧ ¬ False) ∧
    ¬ ∀ r : SelfReceipt, r.claimed = true → False :=
  ⟨receipt_never_authority.2.1, receipt_never_authority.2.2⟩

#print axioms empty_alphabet_fin0_futureReport_eq_iff
#print axioms het_one_separator_blocks_joint
#print axioms shortest_not_unique
#print axioms eq_not_maximal
#print axioms collapse_boundary
#print axioms illegal_source_breaks_maximality
#print axioms persistenceStep_maximal_noWF
#print axioms receipt_can_claim_authority
#print axioms typed_refusal_can_claim_authority

end ClosureControls
