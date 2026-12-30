import AnomalonV000.Core

set_option autoImplicit false

/-!
# AnomalonV000.CompositionalGeneration

AuthorityEffect: None.
Terms: `AnomalonV000.Core` (`Init` only).
Covers:
1. Bilateral obstruction-preserving reductions (`F488`, `F500`) + composition closure
   + forward-only countermodel.
2. Executable acyclic tree gluing (`F503`): `OverlapTree`, `IsArcConsistent`,
   `glueTree`, and formal soundness proof `arcConsistent_glueTree_valid`.
3. 3-cycle `H¹` pairwise-consistent globally-unsatisfiable obstruction (`F492`, `F503`, `CM29`).
4. Compositional failure learning & boundary extension (`CM30` `BQNF`, `CM31`).
5. Monotone compositional coverage (`F491`), grounded-revision shrinkage (`F506`),
   and 7-objective generator divergence (`F507`, `CM32`: `succ` needs ≥100 steps while
   `succ + double` reaches 100 in 9 steps).
-/

namespace AnomalonV000.CompositionalGeneration

open AnomalonV000.Core

/-! ## 1. Bilateral obstruction-preserving reductions (`F488`, `F500`) -/

structure BilateralReduction (X₁ Y₁ W₁ X₂ Y₂ W₂ : Type)
    (V₁ : X₁ → Y₁ → Prop) (O₁ : X₁ → W₁ → Prop)
    (V₂ : X₂ → Y₂ → Prop) (O₂ : X₂ → W₂ → Prop) where
  fwdX : X₂ → X₁
  backY : X₂ → Y₁ → Y₂
  backO : X₂ → W₁ → W₂
  sol_sound : ∀ x y₁, V₁ (fwdX x) y₁ → V₂ x (backY x y₁)
  obs_sound : ∀ x w₁, O₁ (fwdX x) w₁ → O₂ x (backO x w₁)

/-- (`F500`) Bilateral reductions compose, preserving both solutions and obstructions. -/
def BilateralReduction.comp
    {X₁ Y₁ W₁ X₂ Y₂ W₂ X₃ Y₃ W₃ : Type}
    {V₁ : X₁ → Y₁ → Prop} {O₁ : X₁ → W₁ → Prop}
    {V₂ : X₂ → Y₂ → Prop} {O₂ : X₂ → W₂ → Prop}
    {V₃ : X₃ → Y₃ → Prop} {O₃ : X₃ → W₃ → Prop}
    (r₁ : BilateralReduction X₁ Y₁ W₁ X₂ Y₂ W₂ V₁ O₁ V₂ O₂)
    (r₂ : BilateralReduction X₂ Y₂ W₂ X₃ Y₃ W₃ V₂ O₂ V₃ O₃) :
    BilateralReduction X₁ Y₁ W₁ X₃ Y₃ W₃ V₁ O₁ V₃ O₃ where
  fwdX x := r₁.fwdX (r₂.fwdX x)
  backY x y₁ := r₂.backY x (r₁.backY (r₂.fwdX x) y₁)
  backO x w₁ := r₂.backO x (r₁.backO (r₂.fwdX x) w₁)
  sol_sound x y₁ h := r₂.sol_sound x _ (r₁.sol_sound (r₂.fwdX x) y₁ h)
  obs_sound x w₁ h := r₂.obs_sound x _ (r₁.obs_sound (r₂.fwdX x) w₁ h)

/-- (`F488` vs `F500`) Forward-only transfer does NOT reflect infeasibility:
    `a` maps an infeasible `X₂` instance to a feasible `X₁` instance. -/
theorem forward_only_fails_obs_reflection :
    let V₁ : Unit → Bool → Prop := fun _ y => y = true
    let V₂ : Unit → Bool → Prop := fun _ _ => False
    ∃ (a : Unit → Unit) (b : Unit → Bool → Bool),
      (¬ ∃ y₂, V₂ () y₂) ∧ (∃ y₁, V₁ (a ()) y₁) ∧
      (∀ y₁, V₁ (a ()) y₁ → ¬ V₂ () (b () y₁)) :=
  ⟨id, fun _ y => y, fun ⟨_, h⟩ => h, ⟨true, rfl⟩, fun _ _ h => h⟩

/-! ## 2. Executable acyclic tree gluing (`F503`) -/

inductive OverlapTree (S : Type) : Type
  | node (sols : List S) (children : List (OverlapTree S))

inductive AssignTree (S : Type) : Type
  | node (val : S) (children : List (AssignTree S))

def AssignTree.root {S : Type} : AssignTree S → S
  | .node v _ => v

def treeSols {S : Type} : OverlapTree S → List S
  | .node sols _ => sols

mutual
inductive ValidAssign {S : Type} (compat : S → S → Bool) : OverlapTree S → AssignTree S → Prop
  | node {sols : List S} {children : List (OverlapTree S)} {v : S} {assigns : List (AssignTree S)}
      (hv : v ∈ sols)
      (hch : ValidChildren compat v children assigns) :
      ValidAssign compat (.node sols children) (.node v assigns)

inductive ValidChildren {S : Type} (compat : S → S → Bool) :
    S → List (OverlapTree S) → List (AssignTree S) → Prop
  | nil {v : S} : ValidChildren compat v [] []
  | cons {v : S} {c : OverlapTree S} {cs : List (OverlapTree S)}
         {a : AssignTree S} {as : List (AssignTree S)}
      (hcompat : compat v a.root = true)
      (hhead : ValidAssign compat c a)
      (htail : ValidChildren compat v cs as) :
      ValidChildren compat v (c :: cs) (a :: as)
end

def IsArcConsistent {S : Type} (compat : S → S → Bool) : OverlapTree S → Prop
  | .node sols children =>
    sols ≠ [] ∧
    ∀ s ∈ sols, ∀ ch ∈ children,
      IsArcConsistent compat ch ∧ ∃ t ∈ treeSols ch, compat s t = true

private def findCompat {S : Type} (compat : S → S → Bool) (v : S) (sols : List S) : Option S :=
  sols.find? (fun t => compat v t)

/-- Executable root-to-leaf tree propagation (Freuder / Yannakakis). -/
def glueFrom {S : Type} (compat : S → S → Bool) (v : S) : OverlapTree S → Option (AssignTree S)
  | .node sols children =>
    match findCompat compat v sols with
    | none => none
    | some t =>
      match glueChildren compat t children with
      | none => none
      | some cs => some (.node t cs)
where
  glueChildren {S : Type} (compat : S → S → Bool) (v : S) :
      List (OverlapTree S) → Option (List (AssignTree S))
    | [] => some []
    | c :: cs =>
      match glueFrom compat v c, glueChildren compat v cs with
      | some a, some as => some (a :: as)
      | _, _ => none

def glueTree {S : Type} (compat : S → S → Bool) : OverlapTree S → Option (AssignTree S)
  | .node [] _ => none
  | .node (v :: _) children =>
    match glueFrom.glueChildren compat v children with
    | some cs => some (.node v cs)
    | none => none

/-- Helper: `findCompat` succeeds iff some compatible element exists. -/
private theorem findCompat_exists {S : Type} (compat : S → S → Bool) (v : S) (sols : List S)
    (hex : ∃ t ∈ sols, compat v t = true) :
    ∃ t, findCompat compat v sols = some t ∧ t ∈ sols ∧ compat v t = true := by
  cases hf : findCompat compat v sols with
  | some t =>
    exact ⟨t, rfl, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
  | none =>
    obtain ⟨t, ht, hc⟩ := hex
    have hnone := List.find?_eq_none.mp hf t ht
    exact absurd hc hnone

mutual
theorem glueFrom_sound {S : Type} (compat : S → S → Bool) (v : S) (tr : OverlapTree S)
    (hAC : IsArcConsistent compat tr) (hex : ∃ t ∈ treeSols tr, compat v t = true) :
    ∃ a, glueFrom compat v tr = some a ∧ compat v a.root = true ∧ ValidAssign compat tr a := by
  cases tr with
  | node sols children =>
    unfold IsArcConsistent at hAC
    obtain ⟨t, hfind, htmem, hct⟩ := findCompat_exists compat v sols hex
    obtain ⟨cs, hcs, hvalid⟩ := glueChildren_sound compat t children (hAC.2 t htmem)
    refine ⟨.node t cs, ?_, hct, ValidAssign.node htmem hvalid⟩
    unfold glueFrom
    simp [hfind, hcs]
termination_by sizeOf tr

theorem glueChildren_sound {S : Type} (compat : S → S → Bool) (v : S)
    (children : List (OverlapTree S))
    (hAC : ∀ ch ∈ children, IsArcConsistent compat ch ∧ ∃ t ∈ treeSols ch, compat v t = true) :
    ∃ cs, glueFrom.glueChildren compat v children = some cs ∧
      ValidChildren compat v children cs := by
  cases children with
  | nil =>
    exact ⟨[], rfl, ValidChildren.nil⟩
  | cons c rest =>
    have ⟨hcAC, hcEx⟩ := hAC c (List.mem_cons_self ..)
    obtain ⟨a, ha, hca, hva⟩ := glueFrom_sound compat v c hcAC hcEx
    obtain ⟨as, has, hrest⟩ :=
      glueChildren_sound compat v rest (fun ch hm => hAC ch (List.mem_cons_of_mem _ hm))
    refine ⟨a :: as, ?_, ValidChildren.cons hca hva hrest⟩
    simp [glueFrom.glueChildren, ha, has]
termination_by sizeOf children
end

/-- (`F503`) Soundness and completeness of executable acyclic tree gluing. -/
theorem arcConsistent_glueTree_valid {S : Type} (compat : S → S → Bool) (tr : OverlapTree S)
    (hAC : IsArcConsistent compat tr) :
    ∃ a, glueTree compat tr = some a ∧ ValidAssign compat tr a := by
  cases tr with
  | node sols children =>
    unfold IsArcConsistent at hAC
    cases sols with
    | nil => exact absurd rfl hAC.1
    | cons v vs =>
      obtain ⟨cs, hcs, hvalid⟩ := glueChildren_sound compat v children (hAC.2 v (List.mem_cons_self ..))
      refine ⟨.node v cs, ?_, ValidAssign.node (List.mem_cons_self ..) hvalid⟩
      simp [glueTree, hcs]

/-! ## 3. 3-cycle `H¹` obstruction (`F492`, `F503`, `CM29`) -/

/-- (`CM29`, `F503`) Every single edge and every pair of edges of 3-cycle 2-coloring
    is satisfiable, yet no global assignment exists. -/
theorem cm29_three_cycle_h1_obstruction :
    (∃ x0 x1 : Bool, x0 ≠ x1) ∧
    (∃ x0 x1 x2 : Bool, x0 ≠ x1 ∧ x1 ≠ x2) ∧
    (∃ x0 x1 x2 : Bool, x1 ≠ x2 ∧ x2 ≠ x0) ∧
    (∃ x0 x1 x2 : Bool, x2 ≠ x0 ∧ x0 ≠ x1) ∧
    (¬ ∃ x0 x1 x2 : Bool, x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 ≠ x0) := by
  refine ⟨⟨false, true, by decide⟩,
          ⟨false, true, false, by decide, by decide⟩,
          ⟨false, false, true, by decide, by decide⟩,
          ⟨false, true, true, by decide, by decide⟩, ?_⟩
  rintro ⟨x0, x1, x2, h01, h12, h20⟩
  cases x0 <;> cases x1 <;> cases x2 <;> simp_all

/-! ## 4. Compositional failure learning & boundary extension (`CM30`, `CM31`) -/

/-- (`CM30`, `F505`) Scalar `AVG` collides `[1, 5]` and `[2, 3, 4]` at mean `3`,
    diverges after inserting `9` (`5 ≠ 9/2`), while `(sum, count)` is additive. -/
structure SumCount where
  sum : Int
  count : Nat
  deriving DecidableEq, Repr

def SumCount.merge (a b : SumCount) : SumCount := ⟨a.sum + b.sum, a.count + b.count⟩

def SumCount.mean (a : SumCount) (h : 0 < a.count) : QFrac :=
  QFrac.mkPos a.sum a.count h

theorem cm30_avg_insufficient_sumcount_hom :
    let h1 : SumCount := ⟨6, 2⟩   -- [1, 5]
    let h2 : SumCount := ⟨9, 3⟩   -- [2, 3, 4]
    let ins9 : SumCount := ⟨9, 1⟩
    QFrac.eqv (h1.mean (by decide)) (h2.mean (by decide)) ∧
    ¬ QFrac.eqv ((h1.merge ins9).mean (by decide)) ((h2.merge ins9).mean (by decide)) ∧
    ∀ a b c : SumCount, (a.merge b).merge c = a.merge (b.merge c) := by
  refine ⟨by decide, by decide, fun a b c => ?_⟩
  cases a; cases b; cases c
  simp [SumCount.merge, Int.add_assoc, Nat.add_assoc]

/-- (`CM31`, `F504`) Finite-sample underdetermination: two applicability predicates
    agree on all `x < N` and diverge at `x = N`. -/
theorem cm31_finite_sample_underdetermined (N : Nat) :
    let A1 : Nat → Bool := fun _ => true
    let A2 : Nat → Bool := fun x => decide (x ≠ N)
    (∀ x, x < N → A1 x = A2 x) ∧ A1 N ≠ A2 N := by
  refine ⟨fun x hx => ?_, by simp⟩
  have hne : x ≠ N := Nat.ne_of_lt hx
  simp [hne]

/-! ## 5. Coverage monotonicity (`F491`), revision shrinkage (`F506`), & `CM32` (`F507`) -/

/-- Finite-word generator coverage from start state `s` to target `t`. -/
def CoversFrom {X : Type} (G : List (X → X)) (s target : X) : Prop :=
  ∃ w : List (X → X), (∀ g ∈ w, g ∈ G) ∧ w.foldl (fun x f => f x) s = target

/-- (`F491`) Purely additive generator growth yields monotone finite-word coverage. -/
theorem f491_monotone_coverage {X : Type} {G₁ G₂ : List (X → X)}
    (hsub : ∀ g ∈ G₁, g ∈ G₂) {s t : X} (hCov : CoversFrom G₁ s t) :
    CoversFrom G₂ s t := by
  obtain ⟨w, hw, heq⟩ := hCov
  exact ⟨w, fun g hg => hsub g (hw g hg), heq⟩

/-- Helper: words drawn from `[fun n => 2 * n]` keep `0` fixed at `0`. -/
private theorem foldl_double_zero (w : List (Nat → Nat))
    (hw : ∀ g ∈ w, g ∈ ([fun n => 2 * n] : List (Nat → Nat))) :
    w.foldl (fun x f => f x) 0 = 0 := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    have hg : g = (fun n => 2 * n) := by
      simpa using hw g (List.mem_cons_self ..)
    subst hg
    simp only [List.foldl_cons, Nat.mul_zero]
    exact ih fun f hf => hw f (List.mem_cons_of_mem _ hf)

/-- (`F506`) Grounded revision removing `succ` from `{succ, double}` strictly shrinks
    `CoversFrom`: target `1` is reachable from `0` before revision, not after. -/
theorem f506_revision_can_shrink_coverage :
    let succF : Nat → Nat := fun n => n + 1
    let doubleF : Nat → Nat := fun n => 2 * n
    let G₁ : List (Nat → Nat) := [succF, doubleF]
    let G₂ : List (Nat → Nat) := [doubleF]
    (∀ g ∈ G₂, g ∈ G₁) ∧ CoversFrom G₁ 0 1 ∧ ¬ CoversFrom G₂ 0 1 := by
  refine ⟨fun g hg => List.mem_cons_of_mem _ hg, ?_, ?_⟩
  · exact ⟨[fun n => n + 1], fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢
      exact Or.inl hg, rfl⟩
  · rintro ⟨w, hw, heq⟩
    have h0 := foldl_double_zero w hw
    rw [h0] at heq
    cases heq

/-- (`CM32`, `F507`) `succ`-only requires ≥ 100 steps to reach 100 from 0, whereas
    conservative extension `{succ, double}` reaches 100 in 9 steps! -/
inductive GenOp
  | succ | double
  deriving DecidableEq, Repr

def runGenWord (w : List GenOp) (start : Nat) : Nat :=
  w.foldl (fun x op => match op with | .succ => x + 1 | .double => 2 * x) start

theorem succ_only_bound (w : List GenOp) (start : Nat)
    (hOnly : ∀ op ∈ w, op = .succ) :
    runGenWord w start ≤ start + w.length := by
  induction w generalizing start with
  | nil => simp [runGenWord]
  | cons op rest ih =>
    have hop : op = .succ := hOnly op (List.mem_cons_self ..)
    subst hop
    simp only [runGenWord, List.foldl_cons, List.length_cons]
    have hrest := ih (start + 1) (fun o ho => hOnly o (List.mem_cons_of_mem _ ho))
    unfold runGenWord at hrest
    omega

theorem cm32_succ_vs_double :
    (∀ w : List GenOp, (∀ op ∈ w, op = .succ) → runGenWord w 0 = 100 → 100 ≤ w.length) ∧
    (let w9 : List GenOp := [.succ, .double, .succ, .double, .double, .double, .succ, .double, .double]
     w9.length = 9 ∧ runGenWord w9 0 = 100) := by
  refine ⟨fun w hOnly heq => ?_, ⟨rfl, rfl⟩⟩
  have hb := succ_only_bound w 0 hOnly
  omega

end AnomalonV000.CompositionalGeneration
