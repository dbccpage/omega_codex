import CrossDerivationSynthesis
import BeliefSynthesis
import SemiThueCM28
import ObstructionAndRepair
import CorpusTailAndChannel
import SequentialTreg
import Budgets
import Width

set_option autoImplicit false

/-!
# Corrections found by the claim audit

AuthorityEffect: None.
Terms: `Init` only, through the imported modules.

Each section names the ledger claim whose earlier Lean statement did not match its sentence,
and proves the statement the sentence needs, or a counterexample to it. The earlier theorems
stay in their files.
-/

namespace AnomalonV000.AuditRepairs

open AnomalonV000.Core
open AnomalonV000.Core.BitSet
open AnomalonV000.Acquisition

/-! ## ANM-001: closed pairs are maximal rectangles

`Core.closed_pair_iff` is one implication in spite of its name. -/

theorem closed_pair_iff_maximal_rectangle {X T : Type} (V : X → T → Prop)
    (A : X → Prop) (B : T → Prop) :
    ((∀ x, A x ↔ perpR V B x) ∧ (∀ t, B t ↔ perpL V A t)) ↔
      (∀ x t, A x → B t → V x t) ∧
      ∀ (A' : X → Prop) (B' : T → Prop), (∀ x, A x → A' x) → (∀ t, B t → B' t) →
        (∀ x t, A' x → B' t → V x t) → (∀ x, A' x → A x) ∧ (∀ t, B' t → B t) := by
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun x t hx ht => (hA x).mp hx t ht, fun A' B' hAA hBB h => ⟨fun x hx => ?_, fun t ht => ?_⟩⟩
    · exact (hA x).mpr fun t ht => h x t hx (hBB t ht)
    · exact (hB t).mpr fun x hx => h x t (hAA x hx) ht
  · rintro ⟨h, hmax⟩
    refine ⟨fun x => ⟨fun hx t ht => h x t hx ht, fun hx => ?_⟩,
      fun t => ⟨fun ht x hx => h x t hx ht, fun ht => ?_⟩⟩
    · exact (hmax (perpR V B) B (fun x hx t ht => h x t hx ht) (fun _ ht => ht)
        (fun _ _ hx ht => hx _ ht)).1 x hx
    · exact (hmax A (perpL V A) (fun _ hx => hx) (fun t ht x hx => h x t hx ht)
        (fun _ _ hx ht => ht _ hx)).2 t ht

/-- Closed pairs are the fixed points of the double polar. -/
theorem closed_pair_iff_fixed {X T : Type} (V : X → T → Prop) (A : X → Prop) (B : T → Prop) :
    ((∀ x, A x ↔ perpR V B x) ∧ (∀ t, B t ↔ perpL V A t)) ↔
      (∀ x, A x ↔ perpR V (perpL V A) x) ∧ (∀ t, B t ↔ perpL V A t) := by
  have key : (∀ t, B t ↔ perpL V A t) → ∀ x, perpR V B x ↔ perpR V (perpL V A) x := fun hB x =>
    ⟨fun h t ht => h t ((hB t).mpr ht), fun h t ht => h t ((hB t).mp ht)⟩
  exact ⟨fun ⟨hA, hB⟩ => ⟨fun x => (hA x).trans (key hB x), hB⟩,
    fun ⟨hA, hB⟩ => ⟨fun x => (hA x).trans (key hB x).symm, hB⟩⟩

/-! ## ANM-002: monotonicity alone gives the fixed point

`Core.lfpFin_is_fixed` asks for `OpExt`. Starting from the empty set, a monotone operator needs
no such term. -/

private theorem iterF_increasing {n : Nat} (F : BitSet n → BitSet n) (hMono : OpMono F) :
    ∀ k, subset (iterF F k empty) (F (iterF F k empty))
  | 0 => empty_subset _
  | k + 1 => by
    have h : iterF F (k + 1) empty = F (iterF F k empty) := iterF_comm F k empty
    rw [h]; exact hMono _ _ (iterF_increasing F hMono k)

private theorem iterF_closeOp {n : Nat} (F : BitSet n → BitSet n) (hMono : OpMono F) :
    ∀ k, iterF (closeOp empty F) k empty = iterF F k empty
  | 0 => rfl
  | k + 1 => by
    have h1 : iterF (closeOp empty F) (k + 1) empty = closeOp empty F (iterF (closeOp empty F) k empty) :=
      iterF_comm _ k empty
    have h2 : iterF F (k + 1) empty = F (iterF F k empty) := iterF_comm F k empty
    rw [h1, h2, iterF_closeOp F hMono k]
    apply subset_antisymm
    · exact union_subset (empty_subset _) (union_subset (iterF_increasing F hMono k) (subset_refl _))
    · exact subset_trans (subset_union_right _ _) (subset_union_right _ _)

theorem lfpFin_isLeastFixed_of_mono {n : Nat} (F : BitSet n → BitSet n) (hMono : OpMono F) :
    F (lfpFin F) = lfpFin F ∧ ∀ I, F I = I → subset (lfpFin F) I := by
  have hEq : lfpFin (closeOp empty F) = lfpFin F := iterF_closeOp F hMono n
  have hcl := lfpFin_closed (closeOp empty F) (closeOp_ext _ _)
  rw [hEq] at hcl
  refine ⟨subset_antisymm ((closeOp_closed_iff _ _ _).mp hcl).2 (iterF_increasing F hMono n),
    fun I hI => lfpFin_least F hMono (by rw [hI]; exact subset_refl _)⟩

/-! ## ANM-009: cheapest feasible sets are minimal -/

theorem cheapest_is_minimal {n : Nat} (F : BitSet n → Prop) (w : Fin n → Nat)
    (hpos : ∀ i, 0 < w i) {B : BitSet n} (h : IsMinWeight F w B) : MinimalFeasible F B :=
  ⟨h.1, fun C hC hFC => by
    have h1 := h.2 C hFC
    have h2 := weight_lt_of_ssubset_pos w hpos hC
    omega⟩

theorem zero_cost_cheapest_not_minimal :
    let F : BitSet 1 → Prop := fun _ => True
    IsMinWeight F (fun _ => 0) univ ∧ ¬ MinimalFeasible F univ := by
  refine ⟨⟨trivial, fun C _ => Nat.le_of_eq (by simp [weight, listSum, List.finRange])⟩, fun h => ?_⟩
  exact h.2 empty ⟨empty_subset _, fun e => by have := congrFun e 0; simp [empty, univ] at this⟩ trivial

/-! ## ANM-064: when a necessary capability is an obstruction

If the goal fails even with every capability, each capability is vacuously necessary and none is an
obstruction. Otherwise the two notions agree. -/

theorem necessary_iff_obstruction {n : Nat} (F : BitSet n → Prop) (hUp : UpwardClosed F)
    (hF : F univ) (a : Fin n) : CrossDerivationSynthesis.NecessaryCap F a ↔ Obstructions F (singleton a) := by
  constructor
  · intro h
    refine ⟨compl (singleton a), ⟨fun hc => ?_, fun N hN => ?_⟩, (compl_compl _).symm⟩
    · have := h _ hc; simp [compl, BitSet.singleton] at this
    · have : N = univ := by
        apply subset_antisymm (subset_univ _)
        intro i _
        by_cases hi : i = a
        · subst hi
          cases hNi : N i with
          | true => rfl
          | false =>
            refine absurd (subset_antisymm hN.1 fun j hj => ?_) hN.2
            by_cases hji : j = i
            · subst hji; rw [hNi] at hj; cases hj
            · simp [compl, BitSet.singleton, hji]
        · exact hN.1 i (by simp [compl, BitSet.singleton, hi])
      rw [this]; exact hF
  · rintro ⟨M, hM, hE⟩ B hB
    cases hBa : B a with
    | true => rfl
    | false =>
      refine absurd (hUp B M (fun i hi => ?_) hB) hM.1
      cases hMi : M i with
      | true => rfl
      | false =>
        have hc : singleton a i = true := by rw [hE]; simp [compl, hMi]
        have : i = a := by simpa [BitSet.singleton] using hc
        rw [this, hBa] at hi; cases hi

theorem necessary_without_obstruction :
    let F : BitSet 1 → Prop := fun _ => False
    CrossDerivationSynthesis.NecessaryCap F 0 ∧ ¬ Obstructions F (singleton 0) := by
  refine ⟨fun _ h => h.elim, fun ⟨M, hM, hE⟩ => ?_⟩
  have hne : ssubset M univ := ⟨subset_univ _, fun e => by
    have h0 := congrFun hE 0
    rw [e] at h0; simp [BitSet.singleton, compl, univ] at h0⟩
  exact hM.2 univ hne

/-! ## ANM-066: added capabilities and new obstructions

For reachability every obstruction after a new transition was one before. The least obstruction can
still change: a set that was not minimal becomes minimal when a smaller one stops being closed. -/

open GeneralRepairAndGames in
theorem reachability_obstructions_only_shrink {X A : Type} {E0 : X → X → Prop}
    {Ecap : A → X → X → Prop} {B C : InfiniteFixedPoints.Set A} {P T : InfiniteFixedPoints.Set X}
    {s : X} (hBC : ∀ a, B a → C a) {I : InfiniteFixedPoints.Set X}
    (h : NegativeObstruction (EnabledTransition E0 Ecap C) P T s I) :
    NegativeObstruction (EnabledTransition E0 Ecap B) P T s I :=
  ⟨⟨h.1.1, fun x y hx hy he => h.1.2 x y hx hy (he.elim Or.inl fun ⟨a, ha, hs⟩ =>
    Or.inr ⟨a, hBC a ha, hs⟩)⟩, h.2⟩

open GeneralRepairAndGames in
/-- An obstruction that contains no smaller obstruction. -/
def MinimalNegativeObstruction {X : Type} (E : X → X → Prop) (P T : InfiniteFixedPoints.Set X)
    (s : X) (I : InfiniteFixedPoints.Set X) : Prop :=
  NegativeObstruction E P T s I ∧
    ∀ J, NegativeObstruction E P T s J → (∀ x, J x → I x) → ∀ x, I x → J x

/-- States `s = 0`, `u = 1` and a separate target 2. With no edges `{s}` is minimal and `{s, u}` is
not. After the edge `s → u` the set `{s, u}` is minimal. -/
theorem minimal_obstruction_can_be_new :
    let E : Fin 3 → Fin 3 → Prop := fun _ _ => False
    let E' : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1
    let P : InfiniteFixedPoints.Set (Fin 3) := fun _ => True
    let T : InfiniteFixedPoints.Set (Fin 3) := fun x => x = 2
    let I : InfiniteFixedPoints.Set (Fin 3) := fun x => x = 0 ∨ x = 1
    MinimalNegativeObstruction E P T 0 (fun x => x = 0) ∧
      ¬ MinimalNegativeObstruction E P T 0 I ∧ MinimalNegativeObstruction E' P T 0 I := by
  intro E E' P T I
  have h0 : GeneralRepairAndGames.NegativeObstruction E P T 0 (fun x => x = 0) :=
    ⟨⟨fun _ _ => trivial, fun _ _ _ _ h => h.elim⟩, rfl, fun t ht h => by
      have : (0 : Fin 3) = 2 := ht.symm.trans h
      exact absurd this (by decide)⟩
  refine ⟨⟨h0, fun J hJ _ x hx => hx ▸ hJ.2.1⟩, fun h => ?_, ⟨⟨⟨fun _ _ => trivial, ?_⟩, Or.inl rfl, ?_⟩, ?_⟩⟩
  · exact absurd (h.2 _ h0 (fun _ hx => Or.inl hx) 1 (Or.inr rfl)) (by decide)
  · exact fun _ _ _ _ h => Or.inr h.2
  · intro t ht h
    rcases ht with rfl | rfl <;> exact absurd h (by decide)
  · intro J hJ _ x hx
    rcases hx with rfl | rfl
    · exact hJ.2.1
    · exact hJ.1.2 0 1 hJ.2.1 trivial ⟨rfl, rfl⟩

/-- The system of `hitting_set_not_admissible_repair`, for every capability set. The only minimal
obstruction of the unprotected goal is `{0}`, so a set that contains 0 hits them all and reaches the
target. No capability set reaches it without passing the forbidden state 1. -/
theorem hitting_unprotected_obstructions_gives_no_protected_repair :
    let Ecap : Fin 2 → Fin 3 → Fin 3 → Prop := fun a x y =>
      (a.val = 0 ∧ x.val = 0 ∧ y.val = 1) ∨ (a.val = 0 ∧ x.val = 1 ∧ y.val = 2)
    let R : BitSet 2 → Fin 3 → Fin 3 → Prop := fun B =>
      GeneralRepairAndGames.EnabledTransition (fun _ _ => False) Ecap (fun a => B a = true)
    let T : InfiniteFixedPoints.Set (Fin 3) := fun x => x.val = 2
    let F : BitSet 2 → Prop := fun B => GeneralRepairAndGames.ProtectedRepair (R B) (fun _ => True) T 0
    (∀ B, F B ↔ B 0 = true) ∧ (∀ e, Obstructions F e ↔ e = singleton 0) ∧
      ∀ B, ¬ GeneralRepairAndGames.ProtectedRepair (R B) (fun x => x.val ≠ 1) T 0 := by
  intro Ecap R T F
  have stay : ∀ (B : BitSet 2) (P : InfiniteFixedPoints.Set (Fin 3)), (B 0 = true → ¬ P 1) →
      ∀ x y, GeneralRepairAndGames.ProtectedPath (R B) P x y → x = 0 → y = 0 := by
    intro B P hB x y h
    induction h with
    | refl _ => exact id
    | @tail y z _ he _ hz ih =>
      intro hx
      obtain rfl := ih hx
      rcases he with h | ⟨a, ha, ⟨ha0, -, hz1⟩ | ⟨-, h, -⟩⟩
      · exact h.elim
      · have ea : a = 0 := Fin.ext ha0
        have ez : z = 1 := Fin.ext hz1
        exact absurd (ez ▸ hz) (hB (ea ▸ ha))
      · exact absurd h (by decide)
  have hF : ∀ B, F B ↔ B 0 = true := by
    refine fun B => ⟨fun ⟨t, ht, hp⟩ => ?_, fun h => ⟨2, rfl, .tail (y := 1) (.tail (.refl trivial)
      (.inr ⟨0, h, .inl ⟨rfl, rfl, rfl⟩⟩) trivial trivial)
      (.inr ⟨0, h, .inr ⟨rfl, rfl, rfl⟩⟩) trivial trivial⟩⟩
    cases hB : B 0 with
    | true => rfl
    | false =>
      have : t = 0 := stay B _ (fun h => by simp [hB] at h) 0 t hp rfl
      subst this
      exact absurd ht (by decide)
  refine ⟨hF, fun e => ⟨?_, ?_⟩, fun B ⟨t, ht, hp⟩ => ?_⟩
  · rintro ⟨M, ⟨hM, hmax⟩, rfl⟩
    have h0 : M 0 = false := by simpa using fun h => hM ((hF M).mpr h)
    have h1 : M 1 = true := by
      cases h1 : M 1 with
      | true => rfl
      | false =>
        have hs : ssubset M (singleton 1) := by
          refine ⟨fun i hi => ?_, fun e => ?_⟩
          · rcases i with ⟨_ | _ | i, hi'⟩
            · exact absurd (h0.symm.trans hi) (by decide)
            · exact absurd (h1.symm.trans hi) (by decide)
            · omega
          · exact absurd (h1.symm.trans (congrFun e 1)) (by decide)
        exact absurd ((hF _).mp (hmax _ hs)) (by decide)
    funext i
    rcases i with ⟨_ | _ | i, hi⟩
    · change (!M 0) = _; rw [h0]; rfl
    · change (!M 1) = _; rw [h1]; rfl
    · omega
  · rintro rfl
    refine ⟨compl (singleton 0), ⟨fun h => absurd ((hF _).mp h) (by decide), fun A hA => ?_⟩, ?_⟩
    · refine (hF A).mpr ?_
      cases h0 : A 0 with
      | true => rfl
      | false =>
        refine absurd ?_ hA.2
        funext i
        rcases i with ⟨_ | _ | i, hi⟩
        · exact h0.symm
        · exact (hA.1 1 (by decide)).symm
        · omega
    · funext i; simp [compl]
  · have : t = 0 := stay B _ (fun _ h => h rfl) 0 t hp rfl
    subst this
    exact absurd ht (by decide)

/-- Capability 0 is required and capability 1 forbidden: adding 1 to a feasible set breaks it. -/
theorem nonmonotone_goal_new_obstruction :
    let F : BitSet 2 → Prop := fun B => B 0 = true ∧ B 1 = false
    F (singleton 0) ∧ ¬ F (union (singleton 0) (singleton 1)) := by
  refine ⟨by decide, by decide⟩

/-! ## ANM-074: composition of paths that keep their steps

`GeneralRepairAndGames.ProtectedPath` is a proposition, so any two of its proofs are equal and
`protectedPath_comp_assoc` holds by proof irrelevance. `Trace` is data. -/

inductive Trace {X : Type} (E : X → X → Type) (P : X → Prop) : X → X → Type where
  | refl {x : X} (hx : P x) : Trace E P x x
  | tail {x y z : X} (p : Trace E P x y) (e : E y z) (hz : P z) : Trace E P x z

namespace Trace

variable {X : Type} {E : X → X → Type} {P : X → Prop}

theorem source {x y : X} : Trace E P x y → P x
  | refl h => h
  | tail p _ _ => p.source

theorem target {x y : X} : Trace E P x y → P y
  | refl h => h
  | tail _ _ h => h

def comp {x y : X} (p : Trace E P x y) : {z : X} → Trace E P y z → Trace E P x z
  | _, refl _ => p
  | _, tail q e h => tail (p.comp q) e h

def length {x y : X} : Trace E P x y → Nat
  | refl _ => 0
  | tail p _ _ => p.length + 1

theorem comp_assoc {a b c d : X} (p : Trace E P a b) (q : Trace E P b c) (r : Trace E P c d) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction r with
  | refl _ => rfl
  | tail r e h ih => exact congrArg (fun t => tail t e h) ih

theorem id_comp {a b : X} (p : Trace E P a b) : (refl p.source).comp p = p := by
  induction p with
  | refl _ => rfl
  | tail p e h ih => exact congrArg (fun t => tail t e h) ih

theorem comp_id {a b : X} (p : Trace E P a b) : p.comp (refl p.target) = p := rfl

theorem length_comp {a b c : X} (p : Trace E P a b) (q : Trace E P b c) :
    (p.comp q).length = p.length + q.length := by
  induction q with
  | refl _ => rfl
  | tail q e h ih => simp only [comp, length, ih]; omega

/-- Two traces with the same ends can differ, so the laws above say something. -/
theorem not_subsingleton :
    ∃ p q : Trace (fun _ _ : Unit => Unit) (fun _ => True) () (), p ≠ q :=
  ⟨refl trivial, tail (refl trivial) () trivial, fun h => by cases h⟩

/-- Forgetting the steps gives the old proposition. -/
theorem nonempty_iff {X : Type} {E : X → X → Prop} {P : X → Prop} {a b : X} :
    Nonempty (Trace (fun x y => PLift (E x y)) P a b) ↔
      GeneralRepairAndGames.ProtectedPath E P a b := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | refl h => exact .refl h
    | tail p e h ih => exact .tail ih e.down p.target h
  · intro p
    induction p with
    | refl h => exact ⟨.refl h⟩
    | tail _ e _ h ih => exact ih.elim fun q => ⟨.tail q ⟨e⟩ h⟩

end Trace

/-! ## ANM-079: when an abstraction can be read back

`expressible_iff_abstract` shows that a target made of whole classes is enough. The sentence said
it is needed, which is false. -/

section Abstract
open Recovered.ObstructionAndRepair

/-- The exact term, for all seed sets at once: from any point that looks like a target, a target can
be generated. -/
theorem readable_for_all_seeds_iff {Op U V : Type} {ar : Op → Nat}
    (ω : (o : Op) → (Fin (ar o) → U) → U) (ωh : (o : Op) → (Fin (ar o) → V) → V)
    (α : U → V) (T : U → Prop)
    (comm : ∀ o (args : Fin (ar o) → U), α (ω o args) = ωh o fun i => α (args i)) :
    (∀ S : U → Prop, (∃ u, Gen ω S u ∧ T u) ↔ ∃ a, Gen ωh (image α S) a ∧ image α T a) ↔
      ∀ u v, α u = α v → T u → ∃ w, Gen ω (fun x => x = v) w ∧ T w := by
  constructor
  · exact fun h u v huv hu => (h fun x => x = v).mpr ⟨α v, .base ⟨v, rfl, rfl⟩, ⟨u, hu, huv⟩⟩
  · intro h S
    constructor
    · rintro ⟨u, hu, hT⟩
      exact ⟨α u, (image_gen_iff ω ωh α S comm (α u)).mp ⟨u, hu, rfl⟩, ⟨u, hT, rfl⟩⟩
    · rintro ⟨a, ha, t, ht, rfl⟩
      obtain ⟨v, hv, hva⟩ := (image_gen_iff ω ωh α S comm _).mpr ha
      obtain ⟨w, hw, hTw⟩ := h t v hva.symm ht
      refine ⟨w, ?_, hTw⟩
      clear hTw
      induction hw with
      | base e => exact e ▸ hv
      | app o args _ ih => exact .app o args ih

/-- So whole classes are enough and not needed: negation reaches `true` from both points of the one
class, while `true` alone is half of it. -/
theorem readable_target_not_saturated :
    let ω : (o : Unit) → (Fin 1 → Bool) → Bool := fun _ a => !a 0
    let α : Bool → Unit := fun _ => ()
    (∀ u v, α u = α v → u = true → ∃ w, Gen (ar := fun _ => 1) ω (fun x => x = v) w ∧ w = true) ∧
      ¬ ∀ u v, α u = α v → (u = true ↔ v = true) := by
  refine ⟨fun _ v _ _ => ⟨true, ?_, rfl⟩, fun h => by simpa using h true false rfl⟩
  cases v
  · exact .app (ar := fun _ => 1) () (fun _ => false) fun _ => .base rfl
  · exact .base rfl

end Abstract

/-! ## ANM-047: what the rewriting reduction gives

The hypothesis `hdiag` of `cm28_semithue_reach_undecidable_of_universal` ranges over every function
`Code → Bool`, not over computable ones. No indexing satisfies it, and its conclusion is false
classically, because a decision *function* always exists. The reduction itself is sound. -/

section Undecidability
open SemiThueCM28

/-- No type of codes indexes all its own Boolean functions this way. -/
theorem diag_hypothesis_unsatisfiable {Code : Type} (H : Code → Code → Prop)
    (diag : (Code → Bool) → Code) : ¬ ∀ f : Code → Bool, ∀ x, H (diag f) x ↔ f x = false := by
  classical
  intro h
  let f : Code → Bool := fun x => decide (H x x)
  have hf := h f (diag f)
  by_cases hH : H (diag f) (diag f)
  · have := hf.mp hH; simp [f, hH] at this
  · exact hH (hf.mpr (by simp [f, hH]))

/-- A decision function for reachability exists classically. Undecidability is about computability. -/
theorem classical_reach_decider {α : Type} :
    ∃ d : List (STRule α) → List α → List α → Bool, ∀ R u v, d R u v = true ↔ STReach R u v := by
  classical
  exact ⟨fun R u v => decide (STReach R u v), fun R u v => by simp⟩

/-- Relative form. `ClsT` and `ClsW` are any two classes of Boolean functions, for example the
computable ones, such that composing with the encoding of `M` maps the second into the first. If no
function of the first class decides halting of `M`, none of the second decides rewriting. -/
theorem reach_not_in_class_of_halting {q s : Nat} (M : FinTM q s)
    (ClsT : (TMConfig q s → Bool) → Prop)
    (ClsW : (List (TMSym q s) → List (TMSym q s) → Bool) → Prop)
    (closed : ∀ d, ClsW d → ClsT fun c => d (encodeConfig c) (haltWord q s))
    (hard : ¬ ∃ d, ClsT d ∧ ∀ c, d c = true ↔ TMHalts M c) :
    ¬ ∃ d, ClsW d ∧ ∀ u v, d u v = true ↔ STReach (tmToSemiThue M) u v := by
  rintro ⟨d, hd, h⟩
  exact hard ⟨_, closed d hd, fun c => (h _ _).trans (tm_halts_iff_stReach M c).symm⟩

end Undecidability

/-! ## ANM-103: votes do not settle a verdict, a sound certificate does -/

theorem no_vote_rule_is_sound (rule : List Bool → Bool) :
    ¬ ∀ (truth : Bool) (votes : List Bool), rule votes = truth := fun h =>
  absurd ((h true []).symm.trans (h false [])) (by decide)

/-- A certificate settles the verdict against any number of contrary votes. -/
theorem certificate_beats_any_vote {X W : Type} (V : X → Prop) (refutes : X → W → Bool)
    (sound : ∀ x w, refutes x w = true → ¬ V x) {x : X} {w : W} (h : refutes x w = true) (n : Nat) :
    ∃ votes : List Bool, votes.length = n ∧ (∀ v ∈ votes, v = true) ∧ ¬ V x :=
  ⟨List.replicate n true, List.length_replicate, fun _ hv => List.eq_of_mem_replicate hv, sound x w h⟩

/-! ## ANM-105: finitely many minimal members is not enough

Every upward closed set of integers has at most one minimal member, yet a descending sequence has
no increasing pair. The Lean theorem `Budgets.wqo_iff` also asks that the minimal members lie below
every member, which is what the sentence left out. -/

open Recovered.Budgets in
theorem int_finite_minima_not_wqo :
    (∀ U : Int → Prop, ∃ l : List Int, ∀ b, IsMinimum U b → b ∈ l) ∧ ¬ WQO Int := by
  constructor
  · intro U
    by_cases h : ∃ b, IsMinimum U b
    · obtain ⟨b, hb⟩ := h
      refine ⟨[b], fun c hc => ?_⟩
      rcases Int.le_total b c with hle | hle
      · simp [hc.2 b hb.1 hle]
      · simp [hb.2 c hc.1 hle]
    · exact ⟨[], fun b hb => (h ⟨b, hb⟩).elim⟩
  · intro h
    obtain ⟨i, j, hij, hle⟩ := h fun n => -(n : Int)
    omega

/-! ## ANM-026: circular support, in general -/

open InfiniteFixedPoints in
/-- If no fact of `U` is given and every rule for a fact of `U` needs a fact of `U`, then no fact
of `U` is supported. -/
theorem unfounded_not_supported {X : Type} (grounds : Set X) (rules : List (JustRuleInf X))
    (U : Set X) (hg : ∀ x, U x → ¬ grounds x)
    (hr : ∀ r ∈ rules, U r.conclusion → ∃ p ∈ r.premises, U p) :
    ∀ x, U x → ¬ groundedClosureInf grounds rules x := by
  intro x hx h
  have hl := (groundedClosureInf_eq_lfp grounds rules x).mp h
  refine lfpSet_least (justStepInf grounds rules) (fun y => ¬ U y) ?_ x hl hx
  rintro y (hy | ⟨r, hmem, hp, rfl⟩) hU
  · exact hg y hU hy
  · obtain ⟨p, hpm, hpU⟩ := hr r hmem hU
    exact hp p hpm hpU

/-! ## ANM-086: naming one of the point tests costs n bits -/

theorem choosing_costs {n k : Nat} (name : BitVec k → BitVec n) (onto : ∀ y, ∃ c, name c = y) :
    n ≤ k := by
  classical
  have h := (Recovered.Width.exact_width (X := BitVec n) (R := Unit) (fun _ => ()) (fun x => x.toFin)
    (2 ^ n) ?_ () (List.finRange (2 ^ n)) (List.nodup_finRange _)
    (fun y _ => ⟨BitVec.ofFin y, rfl, rfl⟩) (List.length_finRange ..) k).mp
      ⟨fun x => Classical.choose (onto x), fun _ c => (name c).toFin,
        fun x => congrArg BitVec.toFin (Classical.choose_spec (onto x))⟩
  · rw [Recovered.Width.bits_le] at h
    exact (Nat.pow_le_pow_iff_right (by decide)).mp h
  · exact (Recovered.RetentionAndReconstruction.labels_iff_fibreWidth _ _ _).mp
      ⟨fun x => x.toFin, fun _ i => i, fun _ => rfl⟩

/-! ## ANM-101: a transitive symmetry leaves only constants -/

theorem transitive_constant {X V : Type} (G : (X → X) → Prop) (C : X → V)
    (inv : ∀ g, G g → ∀ x, C (g x) = C x) (trans : ∀ x y, ∃ g, G g ∧ g x = y) (x y : X) :
    C x = C y := by
  obtain ⟨g, hg, rfl⟩ := trans x y
  exact (inv g hg x).symm

/-! ## ANM-102: which replays the gate ignores -/

open SequentialTreg in
/-- A replayed true positive is counted again. Only false-positive events carry an identifier. -/
theorem true_positive_replay_counts :
    let cfg : TregConfig :=
      ⟨QFrac.one, by decide, by decide, 1, by decide, false⟩
    (runTreg cfg TregState.init [.tp, .tp]).totalSupp = 2 ∧
    (runTreg cfg TregState.init [.tp]).totalSupp = 1 := by
  decide

/-! ## ANM-044: every play against the environment reaches the goal

`beliefWinSure_ranked_reaches_goal` assumes that the observation stream fits every belief and every
action, reached or not. A game with informative observations has no such stream
(`stream_term_fails_on_probeGame`). Here the environment picks actual states, and nothing is
assumed about observations. -/

section Play
open BeliefSynthesis

variable {n a o : Nat}

/-- Play the ranked plan from actual state `x` against environment moves `env`. -/
def play (G : POGame n a o) (env : Nat → Fin n → Fin a → Fin n) :
    (fuel t : Nat) → BitSet n → Fin n → Option (Nat × BitSet n × Fin n)
  | 0, _, B, x => if beliefGoal G B then some (0, B, x) else none
  | fuel + 1, t, B, x =>
    if beliefGoal G B then some (0, B, x)
    else match rankedAction G B (fuel + 1) with
      | none => none
      | some (u, _) =>
        (play G env fuel (t + 1) (beliefNext G B u (G.obs (env t x u))) (env t x u)).map
          fun r => (r.1 + 1, r.2)

private theorem layer_mono (G : POGame n a o) {i j : Nat} (h : i ≤ j) (c : Fin (2 ^ n))
    (hi : layer G i c = true) : layer G j c = true := by
  induction h with
  | refl => exact hi
  | step _ ih => exact iterF_mono_step _ (closeOp_ext _ _) _ _ c ih

theorem play_reaches_goal (G : POGame n a o) (env : Nat → Fin n → Fin a → Fin n)
    (fair : ∀ t x u, G.enabled x u = true → G.outcomes x u (env t x u) = true) :
    ∀ (fuel t : Nat) (B : BitSet n) (x : Fin n), B x = true → layer G fuel (encodeBitSet B) = true →
      ∃ steps Bf xf, play G env fuel t B x = some (steps, Bf, xf) ∧ steps ≤ fuel ∧
        Bf xf = true ∧ G.T xf = true ∧ G.P xf = true := by
  intro fuel
  induction fuel with
  | zero => intro t B x _ hw; simp [layer, iterF, BitSet.empty] at hw
  | succ j ih =>
    intro t B x hx hw
    cases hg : beliefGoal G B with
    | true =>
      have hsub : subset B (inter G.T G.P) := by simpa [beliefGoal, subsetb] using hg
      have hTP := hsub x hx
      simp only [inter, Bool.and_eq_true] at hTP
      exact ⟨0, B, x, by simp [play, hg], Nat.zero_le _, hx, hTP.1, hTP.2⟩
    | false =>
      obtain ⟨u, k, hact, hlt, hen, hnext⟩ := rankedAction_progress G B (j + 1) hw hg
      have henx := (beliefEnabled_iff G B u).mp hen x hx
      have hin : beliefNext G B u (G.obs (env t x u)) (env t x u) = true := by
        simp only [beliefNext, decide_eq_true_eq]
        exact ⟨trivial, x, hx, fair t x u henx⟩
      have hlay := hnext _ ((beliefNonEmpty_iff _).mpr ⟨_, hin⟩)
      obtain ⟨steps, Bf, xf, hrun, hle, h1, h2, h3⟩ :=
        ih (t + 1) _ _ hin (layer_mono G (Nat.lt_succ_iff.mp hlt) _ hlay)
      exact ⟨steps + 1, Bf, xf, by simp [play, hg, hact, hrun], by omega, h1, h2, h3⟩

/-- From a winning belief, the plan reaches the target from every actual state within `2 ^ n` steps. -/
theorem winning_belief_plays_to_goal (G : POGame n a o) (B : BitSet n)
    (hw : beliefWinSure G (encodeBitSet B) = true) (env : Nat → Fin n → Fin a → Fin n)
    (fair : ∀ t x u, G.enabled x u = true → G.outcomes x u (env t x u) = true)
    (x : Fin n) (hx : B x = true) :
    ∃ steps Bf xf, play G env (2 ^ n) 0 B x = some (steps, Bf, xf) ∧ steps ≤ 2 ^ n ∧
      Bf xf = true ∧ G.T xf = true ∧ G.P xf = true :=
  play_reaches_goal G env fair (2 ^ n) 0 B x hx hw

/-- The older theorem's stream term fails for every stream on the file's own example. -/
theorem stream_term_fails_on_probeGame (obsSeq : Nat → Fin 3) :
    ¬ ∀ (B : BitSet 4) (u : Fin 3) (s : Nat), beliefGoal probeGame B = false →
      beliefEnabled probeGame B u = true →
      beliefNonEmpty (beliefNext probeGame B u (obsSeq s)) = true := by
  intro h
  have key : ∀ o : Fin 3, ∃ B ∈ [BitSet.singleton (0 : Fin 4), singleton (2 : Fin 4)], ∃ u : Fin 3,
      beliefGoal probeGame B = false ∧ beliefEnabled probeGame B u = true ∧
      beliefNonEmpty (beliefNext probeGame B u o) = false := by decide
  obtain ⟨B, _, u, h1, h2, h3⟩ := key (obsSeq 0)
  rw [h B u 0 h1 h2] at h3; cases h3

end Play

end AnomalonV000.AuditRepairs

#print axioms AnomalonV000.AuditRepairs.closed_pair_iff_maximal_rectangle
#print axioms AnomalonV000.AuditRepairs.closed_pair_iff_fixed
#print axioms AnomalonV000.AuditRepairs.lfpFin_isLeastFixed_of_mono
#print axioms AnomalonV000.AuditRepairs.cheapest_is_minimal
#print axioms AnomalonV000.AuditRepairs.zero_cost_cheapest_not_minimal
#print axioms AnomalonV000.AuditRepairs.necessary_iff_obstruction
#print axioms AnomalonV000.AuditRepairs.necessary_without_obstruction
#print axioms AnomalonV000.AuditRepairs.reachability_obstructions_only_shrink
#print axioms AnomalonV000.AuditRepairs.minimal_obstruction_can_be_new
#print axioms AnomalonV000.AuditRepairs.hitting_unprotected_obstructions_gives_no_protected_repair
#print axioms AnomalonV000.AuditRepairs.nonmonotone_goal_new_obstruction
#print axioms AnomalonV000.AuditRepairs.Trace.source
#print axioms AnomalonV000.AuditRepairs.Trace.target
#print axioms AnomalonV000.AuditRepairs.Trace.comp_assoc
#print axioms AnomalonV000.AuditRepairs.Trace.id_comp
#print axioms AnomalonV000.AuditRepairs.Trace.comp_id
#print axioms AnomalonV000.AuditRepairs.Trace.length_comp
#print axioms AnomalonV000.AuditRepairs.Trace.not_subsingleton
#print axioms AnomalonV000.AuditRepairs.Trace.nonempty_iff
#print axioms AnomalonV000.AuditRepairs.readable_for_all_seeds_iff
#print axioms AnomalonV000.AuditRepairs.readable_target_not_saturated
#print axioms AnomalonV000.AuditRepairs.diag_hypothesis_unsatisfiable
#print axioms AnomalonV000.AuditRepairs.classical_reach_decider
#print axioms AnomalonV000.AuditRepairs.reach_not_in_class_of_halting
#print axioms AnomalonV000.AuditRepairs.no_vote_rule_is_sound
#print axioms AnomalonV000.AuditRepairs.certificate_beats_any_vote
#print axioms AnomalonV000.AuditRepairs.int_finite_minima_not_wqo
#print axioms AnomalonV000.AuditRepairs.unfounded_not_supported
#print axioms AnomalonV000.AuditRepairs.choosing_costs
#print axioms AnomalonV000.AuditRepairs.transitive_constant
#print axioms AnomalonV000.AuditRepairs.true_positive_replay_counts
#print axioms AnomalonV000.AuditRepairs.play_reaches_goal
#print axioms AnomalonV000.AuditRepairs.winning_belief_plays_to_goal
#print axioms AnomalonV000.AuditRepairs.stream_term_fails_on_probeGame
