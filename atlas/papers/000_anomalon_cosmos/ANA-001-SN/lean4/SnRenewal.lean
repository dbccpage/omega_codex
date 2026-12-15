import SnKernel

/-!
# ANA-001 `SnRenewal`: terms under which renewal forces `NovelSummary` and `RenewAt` (`Q-08`)

Standalone `Init`-only Lean 4.35.0 module inside `SnPresentation`.
`AuthorityEffect: None`.

The question (Prompt 14, `Q-08`): under what terms does an admission generate an
unavoidable new demand, and are those terms available from the bare inscription `<>`?

This module isolates three terms on an `EndogenousRegime` (from `SnKernel`):

1. `Tower E L`: the retained repertoire was built by admitting, at each stage, a report
   whose meaning is the summary of the repertoire at that moment, and keeping its meaning
   (retention coherence).
2. `LengthSeparating E`: the summary tells repertoires of different sizes apart.
3. `TowerExpressible E`: at every tower stage some report denotes the current summary.

The three terms are a sufficient package, with omission countermodels. They are not
claimed to be necessary. Results on the stated terms only:

- `tower_novel`: terms 1 and 2 give `NovelSummary E L`. The proof compares a tower
  with its proper prefixes; the hypothesis still quantifies over every pair of lists.
- `renewal_package_forces_novel_and_renew`: terms 1, 2 and 3 give `NovelSummary` and
  `RenewAt` at every tower stage.
- `renewal_unbounded`: the three terms give, for every `n`, a tower of `n` pairwise
  distinct reports. Lean's `Nat` indexes stages here as metatheory.
- `subsingleton_blocks_renewal`, `mark_carrier_blocks_renewal`: on a carrier with at most
  one element (the mark presentation is `Unit`), terms 2 and 3 cannot both hold.
- `mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, `cm_drop_tower`:
  each term can fail while the other two hold.
- `consecutive_prefix_renews_without_pairwise_length_separation`: `val = id`, consecutive
  prefixes summarize to their length, and every other list summarizes to `0`. The
  `List.range` tower renews at every stage, while `[]` and `[1]` share a summary.
  Pairwise `LengthSeparating` is not necessary for this tower. It is not a weaker
  hypothesis from which `tower_novel` is derived.
- `package_supplies_first_admission`: terms 2 and 3 yield a `FirstAdmissionSystem` meeting
  all four first-admission terms of `SnArithmetic`.

What this does not show: that the three terms follow from `<>`, that they are the only
possible package, that pairwise `LengthSeparating` is necessary for `tower_novel`,
or anything about carriers other than the regimes defined here.
-/

namespace SnRenewal

open SnKernel

/-! ## 1. The three terms -/

/-- Retention-coherent repertoire: each admitted report denotes the summary of the
repertoire at the moment it was admitted. -/
inductive Tower (E : EndogenousRegime) : List E.R → Prop where
  | nil : Tower E []
  | snoc {L : List E.R} {r : E.R} :
      Tower E L → E.val r = E.summary L → Tower E (L ++ [r])

/-- Pairwise distinct list built by appending elements not already present. -/
inductive FreshChain {α : Type} : List α → Prop where
  | nil : FreshChain []
  | snoc {L : List α} {a : α} : FreshChain L → a ∉ L → FreshChain (L ++ [a])

/-- The summary tells repertoires of different sizes apart. -/
def LengthSeparating (E : EndogenousRegime) : Prop :=
  ∀ L₁ L₂ : List E.R, E.summary L₁ = E.summary L₂ → L₁.length = L₂.length

/-- At every retention-coherent stage, some report denotes the current summary. -/
def TowerExpressible (E : EndogenousRegime) : Prop :=
  ∀ L : List E.R, Tower E L → RenewAt E L

/-! ## 2. Consequences of the terms -/

/-- Every member of a tower denotes the summary of a strictly shorter prefix. -/
theorem tower_mem_prefix {E : EndogenousRegime} {L : List E.R} (hT : Tower E L) :
    ∀ r ∈ L, ∃ L' : List E.R, L'.length < L.length ∧ E.val r = E.summary L' := by
  induction hT with
  | nil => intro r hr; exact nomatch hr
  | @snoc L r0 _ hv ih =>
    intro r hr
    rcases List.mem_append.mp hr with hL | hR
    · obtain ⟨L', hlt, hval⟩ := ih r hL
      refine ⟨L', ?_, hval⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · have hr0 : r = r0 := List.mem_singleton.mp hR
      subst hr0
      refine ⟨L, ?_, hv⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Terms 1 and 2 force `NovelSummary`. -/
theorem tower_novel {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hT : Tower E L) : NovelSummary E L := by
  intro r hr heq
  obtain ⟨L', hlt, hval⟩ := tower_mem_prefix hT r hr
  have hlen := hsep L' L (hval.symm.trans heq)
  omega

/-- Terms 1 and 2 make every tower pairwise distinct. -/
theorem tower_fresh {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hT : Tower E L) : FreshChain L := by
  induction hT with
  | nil => exact FreshChain.nil
  | @snoc L r hT hv ih =>
    exact FreshChain.snoc ih (fun hm => tower_novel hsep hT r hm hv)

/-- Terms 1, 2 and 3 force both `NovelSummary` and `RenewAt` at every tower stage. -/
theorem renewal_package_forces_novel_and_renew {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∀ L : List E.R, Tower E L → NovelSummary E L ∧ RenewAt E L :=
  fun L hT => ⟨tower_novel hsep hT, hexp L hT⟩

/-- Under the three terms, the renewing report is new and extends the tower. -/
theorem tower_extends {E : EndogenousRegime} {L : List E.R}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) (hT : Tower E L) :
    ∃ r : E.R, r ∉ L ∧ Tower E (L ++ [r]) := by
  obtain ⟨r, hv⟩ := hexp L hT
  exact ⟨r, fun hm => tower_novel hsep hT r hm hv, Tower.snoc hT hv⟩

/-- Under the three terms, towers of every finite length exist and are pairwise distinct. -/
theorem renewal_unbounded {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∀ n : Nat, ∃ L : List E.R, Tower E L ∧ FreshChain L ∧ L.length = n
  | 0 => ⟨[], Tower.nil, FreshChain.nil, rfl⟩
  | n + 1 => by
    obtain ⟨L, hT, hF, hlen⟩ := renewal_unbounded hsep hexp n
    obtain ⟨r, hr, hT'⟩ := tower_extends hsep hexp hT
    refine ⟨L ++ [r], hT', FreshChain.snoc hF hr, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-! ## 3. The bare mark does not supply the terms -/

/-- On a carrier with at most one element, a length-separating regime has no tower of length 2. -/
theorem subsingleton_no_tower_two {E : EndogenousRegime}
    (hsub : ∀ x y : E.R, x = y) (hsep : LengthSeparating E) :
    ¬ ∃ L : List E.R, Tower E L ∧ L.length = 2 := by
  rintro ⟨L, hT, hlen⟩
  cases hT with
  | nil => simp at hlen
  | @snoc L0 r hT0 hv =>
    cases L0 with
    | nil => simp at hlen
    | cons b t =>
      have hmem : r ∈ b :: t := by
        rw [hsub r b]
        exact List.Mem.head t
      exact tower_novel hsep hT0 r hmem hv

/-- On a carrier with at most one element, terms 2 and 3 cannot both hold. -/
theorem subsingleton_blocks_renewal {E : EndogenousRegime}
    (hsub : ∀ x y : E.R, x = y) (hsep : LengthSeparating E) :
    ¬ TowerExpressible E := fun hexp =>
  subsingleton_no_tower_two hsub hsep (by
    obtain ⟨L, hT, _, hlen⟩ := renewal_unbounded hsep hexp 2
    exact ⟨L, hT, hlen⟩)

/-- Regime whose report carrier is the mark presentation `Unit` (`Aleph.Mark.Presentation`). -/
abbrev markRegime (M : Type) (val : Unit → M) (summary : List Unit → M) : EndogenousRegime where
  R       := Unit
  M       := M
  val     := val
  summary := summary

/-- Over the mark carrier, a length-separating summary cannot be renewed at every tower stage,
whatever meanings and summary are chosen. -/
theorem mark_carrier_blocks_renewal (M : Type) (val : Unit → M) (summary : List Unit → M)
    (hsep : LengthSeparating (markRegime M val summary)) :
    ¬ TowerExpressible (markRegime M val summary) :=
  subsingleton_blocks_renewal (fun _ _ => rfl) hsep

/-! ## 4. Each term can fail while the other two hold -/

/-- Mark carrier, counting summary, one meaning: the first admission is novel,
then renewal fails (drop term 3). -/
abbrev markCountRegime : EndogenousRegime where
  R       := Unit
  M       := Nat
  val     := fun _ => 0
  summary := List.length

theorem mark_sustains_first_step_only :
    LengthSeparating markCountRegime ∧
      Tower markCountRegime [()] ∧
      NovelSummary markCountRegime [()] ∧
      ¬ RenewAt markCountRegime [()] ∧
      ¬ TowerExpressible markCountRegime := by
  have hsep : LengthSeparating markCountRegime := fun _ _ h => h
  have hT : Tower markCountRegime [()] := Tower.snoc (E := markCountRegime) (L := []) (r := ()) Tower.nil rfl
  refine ⟨hsep, hT, tower_novel hsep hT, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have h01 : (0 : Nat) = 1 := hr
    exact absurd h01 (by decide)
  · intro hexp
    obtain ⟨r, hr⟩ := hexp [()] hT
    have h01 : (0 : Nat) = 1 := hr
    exact absurd h01 (by decide)

/-- Mark carrier, constant summary: renewal holds at every stage, but every renewing report
is already retained (drop term 2). -/
abbrev markConstRegime : EndogenousRegime where
  R       := Unit
  M       := Unit
  val     := fun _ => ()
  summary := fun _ => ()

theorem mark_const_renews_without_novelty :
    TowerExpressible markConstRegime ∧
      ¬ LengthSeparating markConstRegime ∧
      Tower markConstRegime [(), ()] ∧
      ¬ NovelSummary markConstRegime [()] ∧
      (∀ r : markConstRegime.R,
        markConstRegime.val r = markConstRegime.summary [()] → r ∈ ([()] : List Unit)) := by
  refine ⟨fun _ _ => ⟨(), rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 : (0 : Nat) = 1 := h [] [()] rfl
    exact absurd h01 (by decide)
  · exact Tower.snoc (E := markConstRegime) (L := [()]) (r := ())
      (Tower.snoc (E := markConstRegime) (L := []) (r := ()) Tower.nil rfl) rfl
  · intro h
    exact h () (List.Mem.head []) rfl
  · intro r _
    cases r
    exact List.Mem.head []

/-- Infinite carrier with identity meanings and counting summary: terms 2 and 3 hold. -/
abbrev natRegime : EndogenousRegime where
  R       := Nat
  M       := Nat
  val     := id
  summary := List.length

theorem nat_regime_satisfies_package :
    LengthSeparating natRegime ∧ TowerExpressible natRegime :=
  ⟨fun _ _ h => h, fun L _ => ⟨L.length, rfl⟩⟩

/-- `[0, 1, 3]` keeps terms 2 and 3 but is not retention-coherent, and novelty fails (drop term 1). -/
theorem cm_drop_tower :
    LengthSeparating natRegime ∧
      TowerExpressible natRegime ∧
      ¬ NovelSummary natRegime ([0, 1, 3] : List Nat) ∧
      ¬ Tower natRegime ([0, 1, 3] : List Nat) := by
  have hnov : ¬ NovelSummary natRegime ([0, 1, 3] : List Nat) := fun h =>
    h 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl
  refine ⟨nat_regime_satisfies_package.1, nat_regime_satisfies_package.2, hnov, ?_⟩
  intro hT
  exact hnov (tower_novel nat_regime_satisfies_package.1 hT)

/-- The natural-number regime renews without bound. -/
theorem nat_regime_unbounded :
    ∀ n : Nat, ∃ L : List Nat, Tower natRegime L ∧ FreshChain L ∧ L.length = n :=
  renewal_unbounded nat_regime_satisfies_package.1 nat_regime_satisfies_package.2

/-! ## 4b. Pairwise length separation is not necessary for one tower -/

/-- Consecutive prefixes summarize to their length; every other list summarizes to `0`.
`val` is `id`. `tower_novel` is not applied here: pairwise `LengthSeparating` fails. -/
abbrev prefixSummaryRegime : EndogenousRegime where
  R := Nat
  M := Nat
  val := id
  summary := fun L => if L = List.range L.length then L.length else 0

private theorem summary_range (n : Nat) :
    prefixSummaryRegime.summary (List.range n) = n := by
  simp [prefixSummaryRegime, List.length_range]

private theorem range_is_tower : ∀ n : Nat, Tower prefixSummaryRegime (List.range n)
  | 0 => Tower.nil
  | n + 1 => by
    have hv : prefixSummaryRegime.val n = prefixSummaryRegime.summary (List.range n) :=
      (summary_range n).symm
    rw [List.range_succ]
    exact Tower.snoc (range_is_tower n) hv

private theorem range_novel (n : Nat) : NovelSummary prefixSummaryRegime (List.range n) := by
  intro r hr heq
  have hrlt : r < n := List.mem_range.mp hr
  have hrn : r = n := by
    simpa [prefixSummaryRegime, summary_range n] using heq
  exact absurd hrn (Nat.ne_of_lt hrlt)

private theorem range_renew_at (n : Nat) : RenewAt prefixSummaryRegime (List.range n) :=
  ⟨n, (summary_range n).symm⟩

private theorem empty_singleton_summary :
    prefixSummaryRegime.summary ([] : List Nat) = 0 ∧
      prefixSummaryRegime.summary [1] = 0 := by
  simp [prefixSummaryRegime]

theorem consecutive_prefix_renews_without_pairwise_length_separation :
    prefixSummaryRegime.val = id ∧
      prefixSummaryRegime.summary ([] : List Nat) = prefixSummaryRegime.summary [1] ∧
      ¬ LengthSeparating prefixSummaryRegime ∧
      ∀ n : Nat,
        Tower prefixSummaryRegime (List.range n) ∧
          NovelSummary prefixSummaryRegime (List.range n) ∧
          RenewAt prefixSummaryRegime (List.range n) := by
  refine ⟨rfl, ?_, ?_, fun n => ⟨range_is_tower n, range_novel n, range_renew_at n⟩⟩
  · have hs := empty_singleton_summary
    exact hs.1.trans hs.2.symm
  · intro hsep
    have hs := empty_singleton_summary
    have hlen := hsep [] [1] (hs.1.trans hs.2.symm)
    simp at hlen

/-! ## 5. Bridge to `SnArithmetic.FirstAdmission` -/

/-- Terms 2 and 3 yield a `FirstAdmissionSystem` meeting all four first-admission terms.
The four terms are the two-stage fragment of the renewal package. -/
theorem package_supplies_first_admission {E : EndogenousRegime}
    (hsep : LengthSeparating E) (hexp : TowerExpressible E) :
    ∃ F : SnArithmetic.FirstAdmission.FirstAdmissionSystem,
      SnArithmetic.FirstAdmission.T_report F ∧
      SnArithmetic.FirstAdmission.T_retain F ∧
      SnArithmetic.FirstAdmission.T_distinct F ∧
      SnArithmetic.FirstAdmission.T_renew F := by
  obtain ⟨r0, hv0⟩ := hexp [] Tower.nil
  have hT1 : Tower E [r0] := Tower.snoc (L := []) (r := r0) Tower.nil hv0
  obtain ⟨r1, hv1⟩ := hexp [r0] hT1
  have hne : E.summary [] ≠ E.summary [r0] := fun h => by
    have hlen := hsep [] [r0] h
    simp at hlen
  refine ⟨{ R := E.R, M := E.M, cZero := E.summary [], cOne := E.summary [r0], lblNe := hne,
            val0 := E.val, val1 := E.val, count := E.summary, countNil := rfl,
            initRep := some r0, rep1 := [r0] },
          ⟨r0, rfl, hv0⟩, ?_, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨r1, hv1⟩⟩
  intro r h
  cases h
  exact List.Mem.head []

/-! ## 6. Axiom audit -/

#print axioms tower_mem_prefix
#print axioms tower_novel
#print axioms tower_fresh
#print axioms renewal_package_forces_novel_and_renew
#print axioms tower_extends
#print axioms renewal_unbounded
#print axioms subsingleton_no_tower_two
#print axioms subsingleton_blocks_renewal
#print axioms mark_carrier_blocks_renewal
#print axioms mark_sustains_first_step_only
#print axioms mark_const_renews_without_novelty
#print axioms nat_regime_satisfies_package
#print axioms cm_drop_tower
#print axioms nat_regime_unbounded
#print axioms consecutive_prefix_renews_without_pairwise_length_separation
#print axioms package_supplies_first_admission

end SnRenewal
