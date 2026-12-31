/-!
===============================================================================
  ANA000000007 — ADVERSARIAL AUDIT, REFUTATION, AND DROP-IN REPLACEMENT
  "FTL Travel as Causal Category Obstruction" (Lambda-065 v2)
===============================================================================
  Substrate : Lean 4 (Init-only, zero Mathlib, zero sorry, zero Classical.choice)
  Trust base: {propext, Quot.sound}

  AUDIT RECEIPT (2026-12-27, this repo): compiled clean with Lean v4.35.0
  (~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean, file checked
  standalone, Init-only). `#print axioms` run on all 61 theorems:
  16 depend on no axioms, 14 on [propext], 31 on [propext, Quot.sound];
  NO theorem depends on Classical.choice or sorryAx.
  Minimal elaboration repairs made during the audit (statements unchanged):
  (i) `alcubierre_4x_warp_is_16x_not_4x` — final omega steps replaced by two
      explicit Int.mul rearrangements (cast-atom mismatch in the supplied proof);
  (ii) `reachPlus_add_one` — `C.refl a` after `subst` replaced by `C.refl u`;
  (iii) `pair2_ctc_yet_zero_simplicial_betti1` — `by decide` on the Spacelike
      components replaced by `Pair2.noConfusion` (no Decidable instance for the
      structure-projected relation);
  (iv) `sumList_indicator` head case — substituted variable used after `cases hx`;
  (v) `int_le_mul_of_nonneg_of_one_le` — proved via `Int.mul_nonneg` on (d - 1);
  (vi) `walkLen_nodup_verts` — two `▸`-transports replaced by subst / `heq.symm ▸`;
  (vii) `pair1_nonneg` / `pair1_zero_forces_all_zero` — `simp at hLen` / `simpa`
      length-mismatch steps replaced by `Nat.succ_ne_zero` / `Nat.add_right_cancel`;
      the simp forms silently pulled in Classical.choice, the replacements keep
      the whole file inside the stated trust base.
  Format    : Internal adversarial dialectic (DEFENDER vs PROSECUTOR vs REMEDY)
              conducted strictly inside Lean 4.

  Sources audited:
    - ANA000000007-PROBLEM  ("FTL Travel as Causal Category Obstruction")
    - ANA000000007-SOLUTION ("Lambda-065 ftl_obstruction.py", 49 tests)
    - conversation_notes.md (Claude Code implementation & test weakening)

  OVERALL VERDICT BEFORE WE BEGIN:
    The original 10-month-old solution DOES NOT solve the problem as stated.
    Every single one of its 5 "proved theorems" / "verified predictions" is
    either (a) a content-free tautology masquerading as Minkowski physics,
    (b) mathematically FALSE with an explicit finite counterexample, or
    (c) disconnected from the causal category with an arithmetic error.

    Below, PROSECUTOR refutes each claim constructively in Lean 4, DEFENDER
    tries to salvage what can be saved, and REMEDY constructs the exact,
    drop-in mathematical replacement ready to compile and expand.
===============================================================================
-/

namespace ANA000000007

/-!
-------------------------------------------------------------------------------
  PART 0: CORE PRIMITIVES (CAUSAL CATEGORY, SPACELIKE LINKS, DIRECTED CYCLES)
-------------------------------------------------------------------------------
  PROSECUTOR: First, fix a hidden bug in the Python prototype.
  A poset relation `C.le` is REFLEXIVE (`x ≤ x`), so feeding `C.relations`
  directly into a graph cycle detector treats every reflexive self-loop
  `(x, x)` as a 1-cycle unless stripped. We separate strict causal edges
  `(C.le x y ∧ x ≠ y)` from reflexive identities at the type level.
-/

structure Causet (α : Type) where
  le       : α → α → Prop
  refl     : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  trans    : ∀ x y z, le x y → le y z → le x z

def Spacelike {α : Type} (C : Causet α) (a b : α) : Prop :=
  ¬ C.le a b ∧ ¬ C.le b a

abbrev Link (α : Type) := α × α

def ValidFTL {α : Type} (C : Causet α) (F : List (Link α)) : Prop :=
  ∀ e, e ∈ F → Spacelike C e.1 e.2

def extStep {α : Type} (C : Causet α) (F : List (Link α)) (x y : α) : Prop :=
  (C.le x y ∧ x ≠ y) ∨ (x, y) ∈ F

inductive ReachPlus {α : Type} (R : α → α → Prop) : α → α → Prop where
  | single {x y : α} : R x y → ReachPlus R x y
  | step   {x y z : α} : R x y → ReachPlus R y z → ReachPlus R x z

theorem ReachPlus.trans {α : Type} {R : α → α → Prop} {x y z : α}
    (h₁ : ReachPlus R x y) (h₂ : ReachPlus R y z) : ReachPlus R x z := by
  induction h₁ with
  | single h => exact ReachPlus.step h h₂
  | step h _ ih => exact ReachPlus.step h (ih h₂)

def HasCTC {α : Type} (C : Causet α) (F : List (Link α)) : Prop :=
  ∃ x, ReachPlus (extStep C F) x x

def IsSafe {α : Type} (C : Causet α) (F : List (Link α)) : Prop :=
  ¬ HasCTC C F

theorem extStep_irrefl {α : Type} (C : Causet α) (F : List (Link α))
    (hValid : ValidFTL C F) (x : α) : ¬ extStep C F x x := by
  intro h
  cases h with
  | inl hC => exact hC.2 rfl
  | inr hF => exact (hValid (x, x) hF).1 (C.refl x)

theorem reachPlus_base_strict {α : Type} (C : Causet α) {x y : α}
    (h : ReachPlus (extStep C []) x y) : C.le x y ∧ x ≠ y := by
  induction h with
  | single hStep =>
    cases hStep with
    | inl hC => exact hC
    | inr hMem => cases hMem
  | @step a b c hStep _ ih =>
    cases hStep with
    | inr hMem => cases hMem
    | inl hC =>
      refine ⟨C.trans a b c hC.1 ih.1, ?_⟩
      intro heq
      subst heq
      exact hC.2 (C.antisymm a b hC.1 ih.1)

theorem causet_acyclic {α : Type} (C : Causet α) : IsSafe C [] := by
  intro hCTC
  rcases hCTC with ⟨x, hx⟩
  exact (reachPlus_base_strict C hx).2 rfl

-- 1+1D Minkowski lightcone coordinates (u = t + x, v = t - x):
-- x ≼ y  iff  u_x ≤ u_y ∧ v_x ≤ v_y.
def minkLe (p q : Nat × Nat) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2


/-!
===============================================================================
  ROUND 1: THEOREM 1 ("NO-GO FOR BIDIRECTIONAL FTL") IS A TAUTOLOGY
           AND ITS "INTUITION" PROOF IS FALSE
===============================================================================
-/

-- Refutation 1A: Bidirectional cycle requires zero physics, zero poset, zero n ≥ 3.
theorem bidirectional_cycle_is_trivial_tautology
    {α : Type} (R : α → α → Prop) (a b : α) :
    ReachPlus (fun x y => R x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) a a :=
  ReachPlus.step (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (ReachPlus.single (Or.inr (Or.inr ⟨rfl, rfl⟩)))

-- Counterexample 1B: Valid n = 3 Minkowski sprinkling with NO common future or past.
inductive Antichain3 | e0 | e1 | e2
  deriving DecidableEq

def antichain3Coords : Antichain3 → Nat × Nat
  | .e0 => (0, 2)
  | .e1 => (1, 1)
  | .e2 => (2, 0)

def antichain3Causet : Causet Antichain3 where
  le x y := minkLe (antichain3Coords x) (antichain3Coords y)
  refl x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  antisymm x y h1 h2 := by
    rcases h1 with ⟨h1u, h1v⟩
    rcases h2 with ⟨h2u, h2v⟩
    cases x <;> cases y <;> dsimp [antichain3Coords] at h1u h1v h2u h2v <;> first | rfl | omega
  trans x y z h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem antichain3_e0_e1_spacelike : Spacelike antichain3Causet .e0 .e1 := by
  constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
    dsimp [antichain3Causet, minkLe, antichain3Coords] at hu hv <;> omega

theorem antichain3_no_common_future :
    ¬ ∃ c : Antichain3, antichain3Causet.le .e0 c ∧ antichain3Causet.le .e1 c := by
  intro hEx
  rcases hEx with ⟨c, h0, h1⟩
  rcases h0 with ⟨h0u, h0v⟩
  rcases h1 with ⟨h1u, h1v⟩
  cases c <;> dsimp [antichain3Coords] at h0u h0v h1u h1v <;> omega

theorem antichain3_no_common_past :
    ¬ ∃ d : Antichain3, antichain3Causet.le d .e0 ∧ antichain3Causet.le d .e1 := by
  intro hEx
  rcases hEx with ⟨d, h0, h1⟩
  rcases h0 with ⟨h0u, h0v⟩
  rcases h1 with ⟨h1u, h1v⟩
  cases d <;> dsimp [antichain3Coords] at h0u h0v h1u h1v <;> omega

-- Counterexample 1C: Even in a Minkowski diamond with c = top and d = bot,
-- the claimed backward arrows c → b and a → d do NOT exist.
inductive Diamond4 | bot | left | right | top
  deriving DecidableEq

def diamond4Coords : Diamond4 → Nat × Nat
  | .bot   => (0, 0)
  | .left  => (0, 1)
  | .right => (1, 0)
  | .top   => (1, 1)

def diamond4Causet : Causet Diamond4 where
  le x y := minkLe (diamond4Coords x) (diamond4Coords y)
  refl x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  antisymm x y h1 h2 := by
    rcases h1 with ⟨h1u, h1v⟩
    rcases h2 with ⟨h2u, h2v⟩
    cases x <;> cases y <;> dsimp [diamond4Coords] at h1u h1v h2u h2v <;> first | rfl | omega
  trans x y z h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

theorem diamond4_claimed_return_arrows_absent :
    ¬ extStep diamond4Causet [(.left, .right), (.right, .left)] .top .right ∧
    ¬ extStep diamond4Causet [(.left, .right), (.right, .left)] .left .bot := by
  constructor
  · intro h
    cases h with
    | inl hC => rcases hC.1 with ⟨hu, hv⟩; dsimp [diamond4Coords] at hu hv; omega
    | inr hF => simp at hF
  · intro h
    cases h with
    | inl hC => rcases hC.1 with ⟨hu, hv⟩; dsimp [diamond4Coords] at hu hv; omega
    | inr hF => simp at hF


/-!
===============================================================================
  ROUND 2: THEOREM 2 ("54% SAFE UNIDIRECTIONAL FTL") IS MATHEMATICALLY FALSE
           — THE TRUE FRACTION FOR A SINGLE SPACELIKE LINK IS 100%!
===============================================================================
-/

theorem reachPlus_add_one {α : Type} (C : Causet α) (a b : α) :
    ∀ {x y : α}, ReachPlus (extStep C [(a, b)]) x y →
      (C.le x y ∧ x ≠ y) ∨ (C.le x a ∧ C.le b y) := by
  intro x y h
  induction h with
  | @single u v hStep =>
    cases hStep with
    | inl hC => exact Or.inl hC
    | inr hMem =>
      have heq : u = a ∧ v = b := by simpa using hMem
      exact Or.inr ⟨heq.1 ▸ C.refl a, heq.2 ▸ C.refl b⟩
  | @step u v w hStep _ ih =>
    cases hStep with
    | inl hC =>
      cases ih with
      | inl hvw =>
        refine Or.inl ⟨C.trans u v w hC.1 hvw.1, ?_⟩
        intro heq
        subst heq
        exact hC.2 (C.antisymm u v hC.1 hvw.1)
      | inr hva =>
        exact Or.inr ⟨C.trans u v a hC.1 hva.1, hva.2⟩
    | inr hMem =>
      have heq : u = a ∧ v = b := by simpa using hMem
      rcases heq with ⟨hu, hv⟩
      subst hu; subst hv
      cases ih with
      | inl hbw => exact Or.inr ⟨C.refl u, hbw.1⟩
      | inr hba => exact Or.inr ⟨C.refl u, hba.2⟩

-- REFUTATION 2A: 100% (NOT 54%) of single unidirectional spacelike links are safe.
theorem single_spacelike_link_100pct_safe {α : Type} (C : Causet α)
    {a b : α} (hSpace : Spacelike C a b) : IsSafe C [(a, b)] := by
  intro hCTC
  rcases hCTC with ⟨x, hx⟩
  cases reachPlus_add_one C a b hx with
  | inl hStrict => exact hStrict.2 rfl
  | inr hVia => exact hSpace.2 (C.trans b x a hVia.2 hVia.1)

-- Sharp lower bound: ANY unsafe valid FTL proposal MUST contain ≥ 2 links.
theorem minimal_ctc_ftl_size_ge_two {α : Type} (C : Causet α) (F : List (Link α))
    (hValid : ValidFTL C F) (hCTC : HasCTC C F) : 2 ≤ F.length := by
  cases F with
  | nil => exact absurd hCTC (causet_acyclic C)
  | cons e rest =>
    cases rest with
    | nil =>
      have hSpace : Spacelike C e.1 e.2 := hValid e (List.Mem.head [])
      exact absurd hCTC (single_spacelike_link_100pct_safe C hSpace)
    | cons _ _ =>
      simp

-- COUNTEREXAMPLE 2B (Tolman Antitelephone in 1+1D Minkowski lightcone coords):
inductive Tolman4 | b2 | a1 | b1 | a2
  deriving DecidableEq

def tolman4Coords : Tolman4 → Nat × Nat
  | .b2 => (0, 2)
  | .a1 => (1, 3)
  | .b1 => (6, 0)
  | .a2 => (7, 1)

def tolman4Causet : Causet Tolman4 where
  le x y := minkLe (tolman4Coords x) (tolman4Coords y)
  refl x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  antisymm x y h1 h2 := by
    rcases h1 with ⟨h1u, h1v⟩
    rcases h2 with ⟨h2u, h2v⟩
    cases x <;> cases y <;> dsimp [tolman4Coords] at h1u h1v h2u h2v <;> first | rfl | omega
  trans x y z h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

def tolmanLink1 : Link Tolman4 := (.a1, .b1)
def tolmanLink2 : Link Tolman4 := (.a2, .b2)

theorem tolman4_links_spacelike :
    Spacelike tolman4Causet tolmanLink1.1 tolmanLink1.2 ∧
    Spacelike tolman4Causet tolmanLink2.1 tolmanLink2.2 := by
  constructor
  · constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
      dsimp [tolman4Causet, minkLe, tolman4Coords, tolmanLink1] at hu hv <;> omega
  · constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
      dsimp [tolman4Causet, minkLe, tolman4Coords, tolmanLink2] at hu hv <;> omega

theorem tolman4_each_safe_together_ctc :
    IsSafe tolman4Causet [tolmanLink1] ∧
    IsSafe tolman4Causet [tolmanLink2] ∧
    HasCTC tolman4Causet [tolmanLink1, tolmanLink2] := by
  refine ⟨single_spacelike_link_100pct_safe tolman4Causet tolman4_links_spacelike.1,
          single_spacelike_link_100pct_safe tolman4Causet tolman4_links_spacelike.2, ?_⟩
  refine ⟨.a1, ?_⟩
  have h1 : extStep tolman4Causet [tolmanLink1, tolmanLink2] .a1 .b1 :=
    Or.inr (List.Mem.head _)
  have h2 : extStep tolman4Causet [tolmanLink1, tolmanLink2] .b1 .a2 :=
    Or.inl ⟨⟨by decide, by decide⟩, by decide⟩
  have h3 : extStep tolman4Causet [tolmanLink1, tolmanLink2] .a2 .b2 :=
    Or.inr (List.Mem.tail _ (List.Mem.head _))
  have h4 : extStep tolman4Causet [tolmanLink1, tolmanLink2] .b2 .a1 :=
    Or.inl ⟨⟨by decide, by decide⟩, by decide⟩
  exact ReachPlus.step h1 (ReachPlus.step h2 (ReachPlus.step h3 (ReachPlus.single h4)))

-- Refutation of Layer 5 pointwise Subobject Classifier χ : Link → Bool:
theorem safety_not_pointwise_classifier :
    ¬ ∃ χ : Link Tolman4 → Bool,
      ∀ F : List (Link Tolman4), IsSafe tolman4Causet F ↔ (∀ e, e ∈ F → χ e = true) := by
  intro hEx
  rcases hEx with ⟨χ, hSpec⟩
  have h1 : χ tolmanLink1 = true :=
    ((hSpec [tolmanLink1]).mp tolman4_each_safe_together_ctc.1) tolmanLink1 (List.Mem.head _)
  have h2 : χ tolmanLink2 = true :=
    ((hSpec [tolmanLink2]).mp tolman4_each_safe_together_ctc.2.1) tolmanLink2 (List.Mem.head _)
  have hBothSafe : IsSafe tolman4Causet [tolmanLink1, tolmanLink2] := by
    apply (hSpec [tolmanLink1, tolmanLink2]).mpr
    intro e he
    cases he with
    | head _ => exact h1
    | tail _ he2 =>
      cases he2 with
      | head _ => exact h2
      | tail _ hNil => cases hNil
  exact hBothSafe tolman4_each_safe_together_ctc.2.2


/-!
===============================================================================
  ROUND 3: THEOREM 3 & PREDICTION 4 (H_1, β_1, H^1) ARE COMPLETELY FALSE
===============================================================================
-/

def betti1 (v e c : Nat) : Int :=
  (e : Int) - (v : Int) + (c : Int)

def boundary1 {α : Type} [DecidableEq α]
    (edges : List (α × α)) (z : List Int) (v : α) : Int :=
  match edges, z with
  | (u, w) :: es, c :: cs =>
      ((if w = v then c else 0) - (if u = v then c else 0)) + boundary1 es cs v
  | _, _ => 0

def diamond4Hasse : List (Diamond4 × Diamond4) :=
  [(.bot, .left), (.left, .top), (.bot, .right), (.right, .top)]

def diamond4UndirectedLoop : List Int := [1, 1, -1, -1]

-- Counterexample 3A: Acyclic Minkowski diamond (0 FTL, 0 CTCs) has β_1 = 1 ≠ 0 and ker(∂_1) ≠ 0.
theorem diamond4_acyclic_yet_nonzero_H1 :
    IsSafe diamond4Causet [] ∧
    betti1 4 4 1 = 1 ∧
    betti1 4 4 1 ≠ 0 ∧
    (∀ v : Diamond4, boundary1 diamond4Hasse diamond4UndirectedLoop v = 0) := by
  refine ⟨causet_acyclic diamond4Causet, by decide, by decide, ?_⟩
  intro v
  cases v <;> decide

-- Counterexample 3B: Bidirectional 2-event CTC has simplicial β_1 = 0!
inductive Pair2 | e0 | e1
  deriving DecidableEq

def pair2Causet : Causet Pair2 where
  le x y := x = y
  refl _ := rfl
  antisymm _ _ h _ := h
  trans _ _ _ h1 h2 := h1.trans h2

theorem pair2_ctc_yet_zero_simplicial_betti1 :
    Spacelike pair2Causet .e0 .e1 ∧
    HasCTC pair2Causet [(.e0, .e1), (.e1, .e0)] ∧
    betti1 2 1 1 = 0 := by
  refine ⟨⟨fun h => Pair2.noConfusion h, fun h => Pair2.noConfusion h⟩, ?_, by decide⟩
  refine ⟨.e0, ?_⟩
  exact ReachPlus.step (Or.inr (List.Mem.head _))
    (ReachPlus.single (Or.inr (List.Mem.tail _ (List.Mem.head _))))

-- Counterexample 3C: Safe unidirectional FTL increases β_1 while keeping CTC count = 0.
theorem safe_link_increases_betti1_with_zero_ctc :
    Spacelike diamond4Causet .left .right ∧
    IsSafe diamond4Causet [(.left, .right)] ∧
    betti1 4 5 1 > betti1 4 4 1 := by
  have hSp : Spacelike diamond4Causet .left .right := by
    constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
      dsimp [diamond4Causet, minkLe, diamond4Coords] at hu hv <;> omega
  exact ⟨hSp, single_spacelike_link_100pct_safe diamond4Causet hSp, by decide⟩


/-!
===============================================================================
  ROUND 4: THEOREM 5 ("DENSITY THRESHOLD → 1") IS FALSE WITHOUT SPECIFYING
           RANDOM ORIENTATION
===============================================================================
-/

theorem global_time_implies_safe {α : Type} (C : Causet α) (F : List (Link α))
    (τ : α → Int) (hInc : ∀ x y, extStep C F x y → τ x < τ y) :
    IsSafe C F := by
  have hReach : ∀ {x y : α}, ReachPlus (extStep C F) x y → τ x < τ y := by
    intro x y h
    induction h with
    | single hStep => exact hInc _ _ hStep
    | step hStep _ ih =>
      have h1 := hInc _ _ hStep
      omega
  intro hCTC
  rcases hCTC with ⟨x, hx⟩
  have hlt := hReach hx
  omega

-- Counterexample 4: 100% spacelike link density (3/3 pairs on Antichain3) with ZERO CTCs!
def antichain3FullDensityFTL : List (Link Antichain3) :=
  [(.e0, .e1), (.e1, .e2), (.e0, .e2)]

def antichain3Foliation : Antichain3 → Int
  | .e0 => 0
  | .e1 => 1
  | .e2 => 2

theorem full_density_foliated_ftl_zero_ctc :
    ValidFTL antichain3Causet antichain3FullDensityFTL ∧
    antichain3FullDensityFTL.length = 3 ∧
    IsSafe antichain3Causet antichain3FullDensityFTL := by
  refine ⟨?_, rfl, ?_⟩
  · intro e he
    cases he with
    | head _ =>
      constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
        dsimp [antichain3Causet, minkLe, antichain3Coords] at hu hv <;> omega
    | tail _ he2 =>
      cases he2 with
      | head _ =>
        constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
          dsimp [antichain3Causet, minkLe, antichain3Coords] at hu hv <;> omega
      | tail _ he3 =>
        cases he3 with
        | head _ =>
          constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;>
            dsimp [antichain3Causet, minkLe, antichain3Coords] at hu hv <;> omega
        | tail _ hNil => cases hNil
  · apply global_time_implies_safe antichain3Causet antichain3FullDensityFTL antichain3Foliation
    intro x y hStep
    cases hStep with
    | inl hC =>
      rcases hC.1 with ⟨hu, hv⟩
      cases x <;> cases y <;> dsimp [antichain3Coords] at hu hv <;>
        first | exact absurd rfl hC.2 | omega
    | inr hMem =>
      cases hMem with
      | head _ => decide
      | tail _ h2 =>
        cases h2 with
        | head _ => decide
        | tail _ h3 =>
          cases h3 with
          | head _ => decide
          | tail _ hNil => cases hNil


/-!
===============================================================================
  ROUND 5: THEOREM 4 (ALCUBIERRE WARP BUBBLE) — ARITHMETIC CONTRADICTION,
           WRONG WALL-THICKNESS SCALING, AND CAUSAL DISCONNECTION
===============================================================================
-/

def alcubierreEnergyScaled (k v : Int) : Int := -(k * (v * v))

theorem alcubierre_4x_warp_is_16x_not_4x (k v : Int) (hk : 0 < k) (hv : 0 < v) :
    alcubierreEnergyScaled k (4 * v) = 16 * alcubierreEnergyScaled k v ∧
    alcubierreEnergyScaled k (4 * v) ≠ 4 * alcubierreEnergyScaled k v := by
  -- Repair note (2026-12-27 audit): the supplied proof's final `omega` steps did
  -- not close under Lean 4.35.0 (cast-atom mismatch after `exact_mod_cast`).
  -- Same statement, proved via two explicit Int.mul rearrangements instead.
  have hsq : (4 * v) * (4 * v) = 16 * (v * v) := by
    calc (4 * v) * (4 * v)
        = 4 * (v * (4 * v)) := by rw [Int.mul_assoc]
      _ = 4 * (4 * (v * v)) := by rw [Int.mul_left_comm v 4 v]
      _ = 16 * (v * v) := by rw [← Int.mul_assoc]; rfl
  have hdist : k * (16 * (v * v)) = 16 * (k * (v * v)) := by
    rw [← Int.mul_assoc, Int.mul_comm k 16, Int.mul_assoc]
  have hpos : 0 < k * (v * v) := Int.mul_pos hk (Int.mul_pos hv hv)
  dsimp [alcubierreEnergyScaled]
  rw [hsq, hdist]
  constructor <;> omega


/-!
===============================================================================
  PART II: THE REMEDY — COMPLETE, EXACT, DROP-IN REPLACEMENT KERNEL
===============================================================================
-/

namespace Remedy

-- Self-contained `Init`-stable list helpers (definitional unfolding across all Lean 4 versions)

inductive MyNodup {α : Type} : List α → Prop where
  | nil  : MyNodup []
  | cons {a : α} {l : List α} : a ∉ l → MyNodup l → MyNodup (a :: l)

def sumList {α : Type} (f : α → Int) : List α → Int
  | []      => 0
  | a :: tl => f a + sumList f tl

def countIf {α : Type} (p : α → Bool) : List α → Nat
  | []      => 0
  | a :: tl => (if p a then 1 else 0) + countIf p tl

def keepIf {α : Type} (p : α → Bool) : List α → List α
  | []      => []
  | a :: tl => if p a then a :: keepIf p tl else keepIf p tl

def anyOf {α : Type} (p : α → Bool) : List α → Bool
  | []      => false
  | a :: tl => p a || anyOf p tl

def onesList : Nat → List Int
  | 0     => []
  | n + 1 => 1 :: onesList n

def memPair {α : Type} [DecidableEq α] (p : α × α) : List (α × α) → Bool
  | []      => false
  | q :: qs => decide (p = q) || memPair p qs

theorem memPair_eq_true {α : Type} [DecidableEq α] (p : α × α) (l : List (α × α)) :
    memPair p l = true ↔ p ∈ l := by
  induction l with
  | nil =>
    constructor
    · intro h; simp [memPair] at h
    · intro h; cases h
  | cons q qs ih =>
    simp [memPair, Bool.or_eq_true, ih]

theorem anyOf_eq_true {α : Type} (p : α → Bool) (l : List α) :
    anyOf p l = true ↔ ∃ x, x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    constructor
    · intro h; simp [anyOf] at h
    · intro h; rcases h with ⟨_, hx, _⟩; cases hx
  | cons a tl ih =>
    constructor
    · intro h
      dsimp [anyOf] at h
      cases hpa : p a
      · simp [hpa] at h
        rcases ih.mp h with ⟨x, hx, hpx⟩
        exact ⟨x, List.Mem.tail _ hx, hpx⟩
      · exact ⟨a, List.Mem.head _, hpa⟩
    · intro h
      rcases h with ⟨x, hx, hpx⟩
      cases hx with
      | head _ => simp [anyOf, hpx]
      | tail _ hxt =>
        have htl : anyOf p tl = true := ih.mpr ⟨x, hxt, hpx⟩
        simp [anyOf, htl]

theorem sumList_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x, x ∈ l → f x = g x) : sumList f l = sumList g l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp [sumList]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumList_zero {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x, x ∈ l → f x = 0) : sumList f l = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp [sumList]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]
    rfl

theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList (fun x => f x + g x) l = sumList f l + sumList g l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp [sumList]
    rw [ih]
    omega

theorem sumList_neg {α : Type} (l : List α) (f : α → Int) :
    sumList (fun x => -(f x)) l = -(sumList f l) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp [sumList]
    rw [ih]
    omega

theorem sumList_indicator {α : Type} [DecidableEq α]
    (verts : List α) (hnd : MyNodup verts) (x : α) (hx : x ∈ verts) (f : α → Int) :
    sumList (fun v => if x = v then f v else 0) verts = f x := by
  induction hnd with
  | nil => cases hx
  | @cons a tl hnot _ ih =>
    dsimp [sumList]
    cases hx with
    | head _ =>
      have hTail : sumList (fun v => if x = v then f v else 0) tl = 0 := by
        apply sumList_zero
        intro v hv
        have hne : x ≠ v := fun heq => hnot (heq ▸ hv)
        simp [hne]
      simp [hTail]
    | tail _ hxt =>
      have hne : x ≠ a := fun heq => hnot (heq ▸ hxt)
      simp [hne, ih hxt]


/-!
-------------------------------------------------------------------------------
  PILLAR 1: DISCRETE STOKES' THEOREM & POSITIVE 1-CYCLE CONE Z₁⁺(G)
-------------------------------------------------------------------------------
-/

def coboundary0 {α : Type} (τ : α → Int) (u w : α) : Int :=
  τ w - τ u

def pair1 {α : Type} (edges : List (α × α)) (ω : α → α → Int) (z : List Int) : Int :=
  match edges, z with
  | (u, w) :: es, c :: cs => c * ω u w + pair1 es ω cs
  | _, _                  => 0

def pair0 {α : Type} (verts : List α) (τ : α → Int) (b : α → Int) : Int :=
  sumList (fun v => τ v * b v) verts

theorem discrete_stokes {α : Type} [DecidableEq α]
    (verts : List α) (hnd : MyNodup verts)
    (edges : List (α × α)) (hCov : ∀ e, e ∈ edges → e.1 ∈ verts ∧ e.2 ∈ verts)
    (z : List Int) (τ : α → Int) :
    pair1 edges (coboundary0 τ) z = pair0 verts τ (boundary1 edges z) := by
  induction edges generalizing z with
  | nil =>
    dsimp [pair1, pair0, boundary1]
    symm
    apply sumList_zero
    intro v _
    exact Int.mul_zero (τ v)
  | cons e es ih =>
    rcases e with ⟨u, w⟩
    cases z with
    | nil =>
      dsimp [pair1, pair0, boundary1]
      symm
      apply sumList_zero
      intro v _
      exact Int.mul_zero (τ v)
    | cons c cs =>
      have huv : u ∈ verts ∧ w ∈ verts := hCov (u, w) (List.Mem.head _)
      have hCovEs : ∀ e', e' ∈ es → e'.1 ∈ verts ∧ e'.2 ∈ verts :=
        fun e' he' => hCov e' (List.Mem.tail _ he')
      have hIH := ih hCovEs cs
      dsimp [pair1, coboundary0, pair0, boundary1]
      have hSplit :
          sumList (fun v => τ v * (((if w = v then c else 0) - (if u = v then c else 0)) + boundary1 es cs v)) verts =
          sumList (fun v => ((if w = v then τ v * c else 0) + -(if u = v then τ v * c else 0)) + τ v * boundary1 es cs v) verts := by
        apply sumList_congr
        intro v _
        by_cases hw : w = v <;> by_cases hu : u = v <;>
          simp [hw, hu, Int.mul_add, Int.mul_neg] <;> omega
      rw [hSplit, sumList_add, sumList_add, sumList_neg]
      rw [sumList_indicator verts hnd w huv.2 (fun v => τ v * c)]
      rw [sumList_indicator verts hnd u huv.1 (fun v => τ v * c)]
      have hPairEs : sumList (fun v => τ v * boundary1 es cs v) verts = pair1 es (coboundary0 τ) cs :=
        hIH.symm
      rw [hPairEs, Int.mul_sub, Int.mul_comm c (τ w), Int.mul_comm c (τ u)]
      omega

-- Version-independent helper: 0 ≤ c ∧ 1 ≤ d → c ≤ c * d.
theorem int_le_mul_of_nonneg_of_one_le {c d : Int} (hc : 0 ≤ c) (hd : 1 ≤ d) :
    c ≤ c * d := by
  -- Repair note (2026-12-27 audit): the supplied cast-based proof did not close
  -- under Lean 4.35.0 (`exact_mod_cast` atom mismatch). Same statement, proved
  -- from `Int.mul_nonneg` on the factor (d - 1) instead.
  have hnn : 0 ≤ c * (d - 1) := Int.mul_nonneg hc (by omega)
  have h : c * d = c + c * (d - 1) := by
    calc c * d = c * ((d - 1) + 1) := by rw [Int.sub_add_cancel]
      _ = c * (d - 1) + c * 1 := Int.mul_add c (d - 1) 1
      _ = c + c * (d - 1) := by rw [Int.mul_one, Int.add_comm]
  omega

theorem pair1_nonneg {α : Type} (edges : List (α × α)) (ω : α → α → Int) (z : List Int)
    (hLen : edges.length = z.length)
    (hPos : ∀ e, e ∈ edges → (1 : Int) ≤ ω e.1 e.2)
    (hNonneg : ∀ c, c ∈ z → (0 : Int) ≤ c) :
    0 ≤ pair1 edges ω z := by
  induction edges generalizing z with
  | nil =>
    cases z with
    | nil => exact Int.le_refl 0
    | cons _ _ => exact (Nat.succ_ne_zero _ hLen.symm).elim
  | cons e es ih =>
    cases z with
    | nil => exact (Nat.succ_ne_zero _ hLen).elim
    | cons c cs =>
      rcases e with ⟨u, w⟩
      have hLen' : es.length = cs.length := Nat.add_right_cancel hLen
      have h1 : (1 : Int) ≤ ω u w := hPos (u, w) (List.Mem.head _)
      have hc : (0 : Int) ≤ c := hNonneg c (List.Mem.head _)
      have hHead : c ≤ c * ω u w := int_le_mul_of_nonneg_of_one_le hc h1
      have hTail : 0 ≤ pair1 es ω cs :=
        ih cs hLen' (fun e' he' => hPos e' (List.Mem.tail _ he'))
                    (fun c' hc' => hNonneg c' (List.Mem.tail _ hc'))
      dsimp [pair1]
      omega

theorem pair1_zero_forces_all_zero {α : Type} (edges : List (α × α)) (ω : α → α → Int) (z : List Int)
    (hLen : edges.length = z.length)
    (hPos : ∀ e, e ∈ edges → (1 : Int) ≤ ω e.1 e.2)
    (hNonneg : ∀ c, c ∈ z → (0 : Int) ≤ c)
    (hZero : pair1 edges ω z = 0) :
    ∀ c, c ∈ z → c = 0 := by
  induction edges generalizing z with
  | nil =>
    cases z with
    | nil => intro _ hc; cases hc
    | cons _ _ => exact (Nat.succ_ne_zero _ hLen.symm).elim
  | cons e es ih =>
    cases z with
    | nil => exact (Nat.succ_ne_zero _ hLen).elim
    | cons c cs =>
      rcases e with ⟨u, w⟩
      have hLen' : es.length = cs.length := Nat.add_right_cancel hLen
      have hPosEs : ∀ e', e' ∈ es → (1 : Int) ≤ ω e'.1 e'.2 :=
        fun e' he' => hPos e' (List.Mem.tail _ he')
      have hNonnegCs : ∀ c', c' ∈ cs → (0 : Int) ≤ c' :=
        fun c' hc' => hNonneg c' (List.Mem.tail _ hc')
      have h1 : (1 : Int) ≤ ω u w := hPos (u, w) (List.Mem.head _)
      have hc : (0 : Int) ≤ c := hNonneg c (List.Mem.head _)
      have hHead : c ≤ c * ω u w := int_le_mul_of_nonneg_of_one_le hc h1
      have hTail : 0 ≤ pair1 es ω cs := pair1_nonneg es ω cs hLen' hPosEs hNonnegCs
      dsimp [pair1] at hZero
      have hc0 : c = 0 := by omega
      have hTail0 : pair1 es ω cs = 0 := by omega
      intro c' hc'
      cases hc' with
      | head _ => exact hc0
      | tail _ hct => exact ih cs hLen' hPosEs hNonnegCs hTail0 c' hct

-- PILLAR 1 THEOREM: Any global strict time function τ kills the positive 1-cycle cone Z₁⁺(G).
theorem global_time_kills_positive_cycles {α : Type} [DecidableEq α]
    (verts : List α) (hnd : MyNodup verts)
    (edges : List (α × α)) (hCov : ∀ e, e ∈ edges → e.1 ∈ verts ∧ e.2 ∈ verts)
    (τ : α → Int) (hInc : ∀ e, e ∈ edges → τ e.1 < τ e.2)
    (z : List Int) (hLen : edges.length = z.length)
    (hNonneg : ∀ c, c ∈ z → (0 : Int) ≤ c)
    (hCycle : ∀ v, v ∈ verts → boundary1 edges z v = 0) :
    ∀ c, c ∈ z → c = 0 := by
  have hStokes := discrete_stokes verts hnd edges hCov z τ
  have hRHS0 : pair0 verts τ (boundary1 edges z) = 0 := by
    apply sumList_zero
    intro v hv
    rw [hCycle v hv, Int.mul_zero]
  have hLHS0 : pair1 edges (coboundary0 τ) z = 0 := hStokes.trans hRHS0
  have hPos : ∀ e, e ∈ edges → (1 : Int) ≤ coboundary0 τ e.1 e.2 := by
    intro e he
    have hlt := hInc e he
    dsimp [coboundary0]
    omega
  exact pair1_zero_forces_all_zero edges (coboundary0 τ) z hLen hPos hNonneg hLHS0

-- CONVERSE DIRECTION: Every CTC produces an explicit nonzero positive 1-cycle in Z₁⁺(G).
theorem reachPlus_to_positive_chain {α : Type} [DecidableEq α] {R : α → α → Prop} {x y : α}
    (h : ReachPlus R x y) :
    ∃ es : List (α × α),
      es ≠ [] ∧
      (∀ e, e ∈ es → R e.1 e.2) ∧
      (∀ v : α, boundary1 es (onesList es.length) v =
        (if y = v then (1 : Int) else 0) - (if x = v then (1 : Int) else 0)) := by
  induction h with
  | @single u v huv =>
    refine ⟨[(u, v)], by simp, ?_, ?_⟩
    · intro e he
      have : e = (u, v) := by simpa using he
      rw [this]
      exact huv
    · intro w
      simp [boundary1, onesList]
  | @step u v w huv _ ih =>
    rcases ih with ⟨es, _, hall, hbd⟩
    refine ⟨(u, v) :: es, by simp, ?_, ?_⟩
    · intro e he
      cases he with
      | head _ => exact huv
      | tail _ ht => exact hall e ht
    · intro q
      dsimp [List.length, onesList, boundary1]
      rw [hbd q]
      omega

theorem onesList_length (n : Nat) : (onesList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [onesList, ih]

theorem onesList_nonneg (n : Nat) : ∀ c, c ∈ onesList n → (0 : Int) ≤ c := by
  induction n with
  | zero => intro _ hc; cases hc
  | succ k ih =>
    intro c hc
    cases hc with
    | head _ => decide
    | tail _ ht => exact ih c ht

theorem ctc_yields_nonzero_positive_cycle {α : Type} [DecidableEq α] {R : α → α → Prop}
    {x : α} (hCycle : ReachPlus R x x) :
    ∃ es : List (α × α), ∃ z : List Int,
      es.length = z.length ∧
      (∀ e, e ∈ es → R e.1 e.2) ∧
      (∀ c, c ∈ z → (0 : Int) ≤ c) ∧
      (∀ v : α, boundary1 es z v = 0) ∧
      (∃ c, c ∈ z ∧ c ≠ 0) := by
  rcases reachPlus_to_positive_chain hCycle with ⟨es, hne, hall, hbd⟩
  refine ⟨es, onesList es.length, (onesList_length es.length).symm, hall,
          onesList_nonneg es.length, ?_, ?_⟩
  · intro v
    rw [hbd v]
    omega
  · cases es with
    | nil => exact absurd rfl hne
    | cons _ tl =>
      exact ⟨1, List.Mem.head _, by decide⟩


/-!
-------------------------------------------------------------------------------
  PILLAR 2: CONSTRUCTIVE DISCRETE GEROCH SPLITTING THEOREM
            Acyclic(R)  ↔  ∃ Global Strict Time Function τ : α → ℤ
-------------------------------------------------------------------------------
-/

theorem keepIf_mem {α : Type} (p : α → Bool) (l : List α) {x : α} :
    x ∈ keepIf p l ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a tl ih =>
    dsimp [keepIf]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro h; exact ⟨List.Mem.tail _ h.1, h.2⟩
      · intro h
        cases h.1 with
        | head _ => rw [hpa] at h; cases h.2
        | tail _ hxt => exact ⟨hxt, h.2⟩
    · simp only [↓reduceIte]
      constructor
      · intro h
        cases h with
        | head _ => exact ⟨List.Mem.head _, hpa⟩
        | tail _ ht =>
          have h' := ih.mp ht
          exact ⟨List.Mem.tail _ h'.1, h'.2⟩
      · intro h
        cases h.1 with
        | head _ => exact List.Mem.head _
        | tail _ hxt => exact List.Mem.tail _ (ih.mpr ⟨hxt, h.2⟩)

theorem keepIf_length_le {α : Type} (p : α → Bool) (l : List α) :
    (keepIf p l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    dsimp [keepIf]
    cases p a <;> simp <;> omega

theorem keepIf_length_lt {α : Type} (p : α → Bool) (l : List α) (a : α)
    (ha : a ∈ l) (hpa : p a = false) :
    (keepIf p l).length < l.length := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    dsimp [keepIf]
    cases ha with
    | head _ =>
      simp [hpa]
      have hle := keepIf_length_le p tl
      omega
    | tail _ hat =>
      have hlt := ih hat
      cases p b <;> simp <;> omega

theorem nodup_length_le {α : Type} [DecidableEq α] (xs ys : List α)
    (hnd : MyNodup xs) (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons a tl hnot _ ih =>
    let p : α → Bool := fun y => decide (y ≠ a)
    let ys' := keepIf p ys
    have hsub' : ∀ x, x ∈ tl → x ∈ ys' := by
      intro x hx
      apply (keepIf_mem p ys).mpr
      refine ⟨hsub x (List.Mem.tail _ hx), ?_⟩
      have hne : x ≠ a := fun heq => hnot (heq ▸ hx)
      simp [p, hne]
    have hle := ih ys' hsub'
    have hlt : ys'.length < ys.length :=
      keepIf_length_lt p ys a (hsub a (List.Mem.head _)) (by simp [p])
    dsimp [List.length]
    omega

theorem countIf_le_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, x ∈ l → p x = true → q x = true) :
    countIf p l ≤ countIf q l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
    have iht := ih (fun x hx => h x (List.Mem.tail _ hx))
    have ha := h a (List.Mem.head _)
    dsimp [countIf]
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at ha ⊢ <;> omega

theorem countIf_lt_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, x ∈ l → p x = true → q x = true)
    (u : α) (hu : u ∈ l) (hpu : p u = false) (hqu : q u = true) :
    countIf p l < countIf q l := by
  induction l with
  | nil => cases hu
  | cons a tl ih =>
    have hle := countIf_le_of_imp p q tl (fun x hx => h x (List.Mem.tail _ hx))
    dsimp [countIf]
    cases hu with
    | head _ =>
      simp [hpu, hqu]
      omega
    | tail _ hut =>
      have hlt := ih (fun x hx => h x (List.Mem.tail _ hx)) hut
      have ha := h a (List.Mem.head _)
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] at ha ⊢ <;> omega

-- Bounded reachability closure (computable, Init-only)
def reachK {α : Type} (step : α → α → Bool) (verts : List α) : Nat → α → α → Bool
  | 0, x, y     => step x y
  | k + 1, x, y => reachK step verts k x y || anyOf (fun z => step x z && reachK step verts k z y) verts

theorem reachK_sound {α : Type} (step : α → α → Bool) (verts : List α) :
    ∀ k x y, reachK step verts k x y = true → ReachPlus (fun a b => step a b = true) x y := by
  intro k
  induction k with
  | zero =>
    intro x y h
    exact ReachPlus.single h
  | succ k ih =>
    intro x y h
    dsimp [reachK] at h
    cases h0 : reachK step verts k x y
    · simp [h0] at h
      rcases (anyOf_eq_true _ verts).mp h with ⟨z, _, hz⟩
      have hxz : step x z = true := by cases h1 : step x z <;> simp [h1] at hz ⊢
      have hzy : reachK step verts k z y = true := by simp [hxz] at hz; exact hz
      exact ReachPlus.step hxz (ih z y hzy)
    · exact ih x y h0

theorem reachK_mono {α : Type} (step : α → α → Bool) (verts : List α) (k : Nat) (x y : α)
    (h : reachK step verts k x y = true) : reachK step verts (k + 1) x y = true := by
  simp [reachK, h]

theorem reachK_le {α : Type} (step : α → α → Bool) (verts : List α) {k m : Nat}
    (hkm : k ≤ m) (x y : α) (h : reachK step verts k x y = true) :
    reachK step verts m x y = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact reachK_mono step verts _ x y ih

inductive WalkLen {α : Type} (R : α → α → Prop) : α → α → Nat → Prop where
  | single {x y : α} : R x y → WalkLen R x y 0
  | step   {x y z : α} {k : Nat} : R x y → WalkLen R y z k → WalkLen R x z (k + 1)

theorem reachPlus_to_walkLen {α : Type} {R : α → α → Prop} {x y : α}
    (h : ReachPlus R x y) : ∃ k, WalkLen R x y k := by
  induction h with
  | single hStep => exact ⟨0, WalkLen.single hStep⟩
  | step hStep _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, WalkLen.step hStep hk⟩

theorem walkLen_to_reachK {α : Type} (step : α → α → Bool) (verts : List α)
    (hAll : ∀ z : α, z ∈ verts) {x y : α} {k : Nat}
    (h : WalkLen (fun a b => step a b = true) x y k) :
    reachK step verts k x y = true := by
  induction h with
  | single hStep => exact hStep
  | @step u v w m huv _ ih =>
    dsimp [reachK]
    have hAny : anyOf (fun z => step u z && reachK step verts m z w) verts = true :=
      (anyOf_eq_true _ verts).mpr ⟨v, hAll v, by simp [huv, ih]⟩
    simp [hAny]

theorem walkLen_nodup_verts {α : Type} {R : α → α → Prop}
    (hAcyc : ∀ x, ¬ ReachPlus R x x) :
    ∀ {x y : α} {k : Nat}, WalkLen R x y k →
      ∃ vs : List α, MyNodup vs ∧ vs.length = k + 2 ∧
        ∀ w, w ∈ vs → w = x ∨ ReachPlus R x w := by
  intro x y k h
  induction h with
  | @single u v huv =>
    have hne : u ≠ v := by
      intro heq
      subst heq
      exact hAcyc _ (ReachPlus.single huv)
    refine ⟨[u, v], MyNodup.cons (by simp [hne]) (MyNodup.cons (by simp) MyNodup.nil), rfl, ?_⟩
    intro w hw
    cases hw with
    | head _ => exact Or.inl rfl
    | tail _ h2 =>
      cases h2 with
      | head _ => exact Or.inr (ReachPlus.single huv)
      | tail _ hNil => cases hNil
  | @step u v w m huv _ ih =>
    rcases ih with ⟨vs, hnd, hlen, hreach⟩
    have hnot : u ∉ vs := by
      intro hu
      cases hreach u hu with
      | inl heq =>
        have huv' : R u u := heq.symm ▸ huv
        exact hAcyc u (ReachPlus.single huv')
      | inr hvu => exact hAcyc u (ReachPlus.step huv hvu)
    refine ⟨u :: vs, MyNodup.cons hnot hnd, by simp [hlen], ?_⟩
    intro q hq
    cases hq with
    | head _ => exact Or.inl rfl
    | tail _ hqt =>
      cases hreach q hqt with
      | inl heq => exact Or.inr (heq ▸ ReachPlus.single huv)
      | inr hvq => exact Or.inr (ReachPlus.step huv hvq)

theorem reachK_complete_of_acyclic {α : Type} [DecidableEq α]
    (verts : List α) (hAll : ∀ z : α, z ∈ verts)
    (step : α → α → Bool)
    (hAcyc : ∀ x, ¬ ReachPlus (fun a b => step a b = true) x x)
    {x y : α} (h : ReachPlus (fun a b => step a b = true) x y) :
    reachK step verts verts.length x y = true := by
  rcases reachPlus_to_walkLen h with ⟨k, hwk⟩
  rcases walkLen_nodup_verts hAcyc hwk with ⟨vs, hnd, hlen, _⟩
  have hle : vs.length ≤ verts.length := nodup_length_le vs verts hnd (fun w _ => hAll w)
  have hk : k ≤ verts.length := by omega
  exact reachK_le step verts hk x y (walkLen_to_reachK step verts hAll hwk)

-- Canonical discrete Geroch time function: strict causal past volume!
def gerochTime {α : Type} (step : α → α → Bool) (verts : List α) (v : α) : Int :=
  Int.ofNat (countIf (fun u => reachK step verts verts.length u v) verts)

-- PILLAR 2 THEOREM: Constructive Discrete Geroch Splitting Theorem!
theorem discrete_geroch_iff {α : Type} [DecidableEq α]
    (verts : List α) (hAll : ∀ z : α, z ∈ verts)
    (step : α → α → Bool) :
    (∀ x, ¬ ReachPlus (fun a b => step a b = true) x x) ↔
    (∃ τ : α → Int, ∀ x y, step x y = true → τ x < τ y) := by
  constructor
  · intro hAcyc
    refine ⟨gerochTime step verts, ?_⟩
    intro x y hxy
    have hImp : ∀ u, u ∈ verts →
        reachK step verts verts.length u x = true →
        reachK step verts verts.length u y = true := by
      intro u _ hux
      have hRux := reachK_sound step verts verts.length u x hux
      exact reachK_complete_of_acyclic verts hAll step hAcyc
        (ReachPlus.trans hRux (ReachPlus.single hxy))
    have huxFalse : reachK step verts verts.length x x = false := by
      cases hxx : reachK step verts verts.length x x
      · rfl
      · exact absurd (reachK_sound step verts verts.length x x hxx) (hAcyc x)
    have hxyTrue : reachK step verts verts.length x y = true :=
      reachK_complete_of_acyclic verts hAll step hAcyc (ReachPlus.single hxy)
    have hLt :
        countIf (fun u => reachK step verts verts.length u x) verts <
        countIf (fun u => reachK step verts verts.length u y) verts :=
      countIf_lt_of_imp _ _ verts hImp x (hAll x) huxFalse hxyTrue
    dsimp [gerochTime]
    omega
  · intro hEx x hx
    rcases hEx with ⟨τ, hInc⟩
    have hStrict : ∀ {a b : α}, ReachPlus (fun u v => step u v = true) a b → τ a < τ b := by
      intro a b h
      induction h with
      | single hStep => exact hInc _ _ hStep
      | step hStep _ ih =>
        have h1 := hInc _ _ hStep
        omega
    have hlt := hStrict hx
    omega


/-!
-------------------------------------------------------------------------------
  PILLAR 3: CATEGORICAL SKELETAL CONDENSATION OBSTRUCTION
-------------------------------------------------------------------------------
-/

def extPre {α : Type} (C : Causet α) (F : List (Link α)) (x y : α) : Prop :=
  x = y ∨ ReachPlus (extStep C F) x y

def sccEquiv {α : Type} (C : Causet α) (F : List (Link α)) (x y : α) : Prop :=
  extPre C F x y ∧ extPre C F y x

theorem extPre_refl {α : Type} (C : Causet α) (F : List (Link α)) (x : α) :
    extPre C F x x := Or.inl rfl

theorem extPre_trans {α : Type} (C : Causet α) (F : List (Link α)) {x y z : α}
    (h₁ : extPre C F x y) (h₂ : extPre C F y z) : extPre C F x z := by
  cases h₁ with
  | inl hxy => subst hxy; exact h₂
  | inr hxy =>
    cases h₂ with
    | inl hyz => subst hyz; exact Or.inr hxy
    | inr hyz => exact Or.inr (ReachPlus.trans hxy hyz)

theorem sccEquiv_equivalence {α : Type} (C : Causet α) (F : List (Link α)) :
    Equivalence (sccEquiv C F) where
  refl x := ⟨extPre_refl C F x, extPre_refl C F x⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 := ⟨extPre_trans C F h1.1 h2.1, extPre_trans C F h2.2 h1.2⟩

theorem safe_iff_skeletal {α : Type} (C : Causet α) (F : List (Link α))
    (hValid : ValidFTL C F) :
    IsSafe C F ↔ (∀ x y : α, sccEquiv C F x y → x = y) := by
  constructor
  · intro hSafe x y hScc
    cases hScc.1 with
    | inl heq => exact heq
    | inr hxy =>
      cases hScc.2 with
      | inl heq => exact heq.symm
      | inr hyx => exact absurd ⟨x, ReachPlus.trans hxy hyx⟩ hSafe
  · intro hSkel hCTC
    rcases hCTC with ⟨x, hx⟩
    cases hx with
    | single hxx => exact extStep_irrefl C F hValid x hxx
    | @step _ y _ hxy hyx =>
      have hEq : x = y := hSkel x y ⟨Or.inr (ReachPlus.single hxy), Or.inr hyx⟩
      subst hEq
      exact extStep_irrefl C F hValid x hxy

-- When safe, `(α, extPre C F)` IS a valid extended Causet (solving the Prime Directive).
def extendCauset {α : Type} (C : Causet α) (F : List (Link α))
    (hValid : ValidFTL C F) (hSafe : IsSafe C F) : Causet α where
  le       := extPre C F
  refl     := extPre_refl C F
  antisymm := fun x y h1 h2 => (safe_iff_skeletal C F hValid).mp hSafe x y ⟨h1, h2⟩
  trans    := fun _ _ _ h1 h2 => extPre_trans C F h1 h2


/-!
-------------------------------------------------------------------------------
  PILLAR 4: GRAND 4-WAY CHRONOLOGY PROTECTION EQUIVALENCE
-------------------------------------------------------------------------------
-/

def extStepBool {α : Type} [DecidableEq α] (leB : α → α → Bool)
    (F : List (Link α)) (x y : α) : Bool :=
  (leB x y && decide (x ≠ y)) || memPair (x, y) F

theorem extStepBool_iff {α : Type} [DecidableEq α] (C : Causet α)
    (leB : α → α → Bool) (hLeB : ∀ x y, leB x y = true ↔ C.le x y)
    (F : List (Link α)) (x y : α) :
    extStepBool leB F x y = true ↔ extStep C F x y := by
  dsimp [extStepBool, extStep]
  simp [Bool.or_eq_true, Bool.and_eq_true, hLeB, memPair_eq_true]

theorem reachPlus_congr {α : Type} {R S : α → α → Prop}
    (hEq : ∀ x y, R x y ↔ S x y) {x y : α} :
    ReachPlus R x y ↔ ReachPlus S x y := by
  constructor
  · intro h
    induction h with
    | single hStep => exact ReachPlus.single ((hEq _ _).mp hStep)
    | step hStep _ ih => exact ReachPlus.step ((hEq _ _).mp hStep) ih
  · intro h
    induction h with
    | single hStep => exact ReachPlus.single ((hEq _ _).mpr hStep)
    | step hStep _ ih => exact ReachPlus.step ((hEq _ _).mpr hStep) ih

def PositiveCycleConeTrivial {α : Type} [DecidableEq α] (C : Causet α) (F : List (Link α)) : Prop :=
  ∀ (es : List (α × α)) (z : List Int),
    es.length = z.length →
    (∀ e, e ∈ es → extStep C F e.1 e.2) →
    (∀ c, c ∈ z → (0 : Int) ≤ c) →
    (∀ v : α, boundary1 es z v = 0) →
    (∀ c, c ∈ z → c = 0)

theorem chronology_protection_quad_equivalence {α : Type} [DecidableEq α]
    (C : Causet α) (leB : α → α → Bool) (hLeB : ∀ x y, leB x y = true ↔ C.le x y)
    (verts : List α) (hnd : MyNodup verts) (hAll : ∀ x : α, x ∈ verts)
    (F : List (Link α)) (hValid : ValidFTL C F) :
    (IsSafe C F ↔ (∃ τ : α → Int, ∀ x y, extStep C F x y → τ x < τ y)) ∧
    ((∃ τ : α → Int, ∀ x y, extStep C F x y → τ x < τ y) ↔ PositiveCycleConeTrivial C F) ∧
    (PositiveCycleConeTrivial C F ↔ IsSafe C F) ∧
    (IsSafe C F ↔ (∀ x y : α, sccEquiv C F x y → x = y)) := by
  have hStepEq : ∀ x y, (extStepBool leB F x y = true) ↔ extStep C F x y :=
    extStepBool_iff C leB hLeB F
  -- (1) → (2)
  have h12 : IsSafe C F → ∃ τ : α → Int, ∀ x y, extStep C F x y → τ x < τ y := by
    intro hSafe
    have hAcycB : ∀ x, ¬ ReachPlus (fun a b => extStepBool leB F a b = true) x x := by
      intro x hx
      exact hSafe ⟨x, (reachPlus_congr hStepEq).mp hx⟩
    rcases (discrete_geroch_iff verts hAll (extStepBool leB F)).mp hAcycB with ⟨τ, hτ⟩
    exact ⟨τ, fun x y hxy => hτ x y ((hStepEq x y).mpr hxy)⟩
  -- (2) → (3)
  have h23 : (∃ τ : α → Int, ∀ x y, extStep C F x y → τ x < τ y) → PositiveCycleConeTrivial C F := by
    intro hEx es z hLen hEdges hNonneg hBdry
    rcases hEx with ⟨τ, hτ⟩
    exact global_time_kills_positive_cycles verts hnd es
      (fun e _ => ⟨hAll e.1, hAll e.2⟩) τ
      (fun e he => hτ e.1 e.2 (hEdges e he))
      z hLen hNonneg (fun v _ => hBdry v)
  -- (3) → (1)
  have h31 : PositiveCycleConeTrivial C F → IsSafe C F := by
    intro hCone hCTC
    rcases hCTC with ⟨x, hx⟩
    rcases ctc_yields_nonzero_positive_cycle hx with ⟨es, z, hLen, hEdges, hNonneg, hBdry, c, hcm, hcne⟩
    exact hcne (hCone es z hLen hEdges hNonneg hBdry c hcm)
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩,
         ⟨h23, fun h3 => h12 (h31 h3)⟩,
         ⟨h31, fun h1 => h23 (h12 h1)⟩,
         safe_iff_skeletal C F hValid⟩


/-!
-------------------------------------------------------------------------------
  PILLAR 5: UNIVERSAL LORENTZ-BOOST TOLMAN NO-GO THEOREM
            & THE DOWNWARD-CLOSED INDEPENDENCE COMPLEX S(C)
-------------------------------------------------------------------------------
-/

def mink2Causet : Causet (Nat × Nat) where
  le := minkLe
  refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  antisymm p q h1 h2 := by
    rcases p with ⟨u1, v1⟩
    rcases q with ⟨u2, v2⟩
    rcases h1 with ⟨hu1, hv1⟩
    rcases h2 with ⟨hu2, hv2⟩
    have hu : u1 = u2 := Nat.le_antisymm hu1 hu2
    have hv : v1 = v2 := Nat.le_antisymm hv1 hv2
    subst hu; subst hv; rfl
  trans _ _ _ h1 h2 := ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩

def labTime (p : Nat × Nat) : Nat := p.1 + p.2
def boostTime (k : Nat) (p : Nat × Nat) : Nat := p.1 + k * k * p.2

-- Both labTime and boostTime (for k ≥ 1) are valid causal time functions on all of ℕ × ℕ.
theorem boostTime_causal_monotone (k : Nat) (hk : 0 < k) (p q : Nat × Nat)
    (hle : minkLe p q) (hne : p ≠ q) :
    boostTime k p < boostTime k q := by
  rcases p with ⟨u1, v1⟩
  rcases q with ⟨u2, v2⟩
  rcases hle with ⟨hu, hv⟩
  have hkk : 0 < k * k := Nat.mul_pos hk hk
  dsimp [boostTime]
  by_cases huv : v1 = v2
  · subst huv
    have hult : u1 < u2 := by
      rcases Nat.lt_or_eq_of_le hu with h | h
      · exact h
      · subst h; exact absurd rfl hne
    omega
  · have hvlt : v1 < v2 := Nat.lt_of_le_of_ne hv huv
    have hmul : k * k * v1 < k * k * v2 := Nat.mul_lt_mul_of_pos_left hvlt hkk
    omega

-- PILLAR 5A: Universal Constructive Tolman Antitelephone No-Go Theorem!
theorem universal_lorentz_boost_tolman_nogo (du dvNeg : Nat)
    (hdv : 0 < dvNeg) (hfwd : dvNeg < du) :
    let k  := du + 1
    let p0 : Nat × Nat := (k * k * dvNeg, k * dvNeg)
    let p1 : Nat × Nat := (k * k * dvNeg + k * du, 0)
    let p2 : Nat × Nat := (k * du, du)
    Spacelike mink2Causet p0 p1 ∧
    Spacelike mink2Causet p1 p2 ∧
    labTime p0 < labTime p1 ∧
    boostTime k p1 < boostTime k p2 ∧
    (p2.1 < p0.1 ∧ p2.2 < p0.2) ∧
    HasCTC mink2Causet [(p0, p1), (p1, p2)] := by
  intro k p0 p1 p2
  have hdu : 0 < du := Nat.lt_trans hdv hfwd
  have hk  : 0 < k  := Nat.succ_pos du
  have hkk : 0 < k * k := Nat.mul_pos hk hk
  have hkdu : 0 < k * du := Nat.mul_pos hk hdu
  have hkdv : 0 < k * dvNeg := Nat.mul_pos hk hdv
  have hkkdv : 0 < k * k * dvNeg := Nat.mul_pos hkk hdv
  have hLabStep : k * dvNeg < k * du := Nat.mul_lt_mul_of_pos_left hfwd hk
  have hBoostStep : k * k * dvNeg < k * k * du := Nat.mul_lt_mul_of_pos_left hfwd hkk
  have hp2u : k * du < k * k * dvNeg := by
    have h1 : k * du < k * k := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self du) hk
    have h2 : k * k ≤ k * k * dvNeg := by
      calc k * k = k * k * 1 := (Nat.mul_one _).symm
        _ ≤ k * k * dvNeg := Nat.mul_le_mul_left (k * k) hdv
    exact Nat.lt_of_lt_of_le h1 h2
  have hp2v : du < k * dvNeg := by
    have h1 : du < k := Nat.lt_succ_self du
    have h2 : k ≤ k * dvNeg := by
      calc k = k * 1 := (Nat.mul_one _).symm
        _ ≤ k * dvNeg := Nat.mul_le_mul_left k hdv
    exact Nat.lt_of_lt_of_le h1 h2
  refine ⟨?_, ?_, ?_, ?_, ⟨hp2u, hp2v⟩, ?_⟩
  · -- Spacelike p0 p1
    constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;> dsimp [p0, p1] at hu hv <;> omega
  · -- Spacelike p1 p2
    constructor <;> intro h <;> rcases h with ⟨hu, hv⟩ <;> dsimp [p1, p2] at hu hv <;> omega
  · -- Strictly forward in lab frame: labTime p0 < labTime p1
    dsimp [labTime, p0, p1]
    omega
  · -- Strictly forward in boosted frame: boostTime k p1 < boostTime k p2
    dsimp [boostTime, p1, p2]
    omega
  · -- 3-event CTC: p0 --FTL1--> p1 --FTL2--> p2 --timelike--> p0
    refine ⟨p0, ?_⟩
    have hLeg1 : extStep mink2Causet [(p0, p1), (p1, p2)] p0 p1 :=
      Or.inr (List.Mem.head _)
    have hLeg2 : extStep mink2Causet [(p0, p1), (p1, p2)] p1 p2 :=
      Or.inr (List.Mem.tail _ (List.Mem.head _))
    have hNe : p2 ≠ p0 := by
      intro heq
      have : p2.1 = p0.1 := congrArg Prod.fst heq
      dsimp [p0, p2] at this
      omega
    have hLeg3 : extStep mink2Causet [(p0, p1), (p1, p2)] p2 p0 :=
      Or.inl ⟨⟨Nat.le_of_lt hp2u, Nat.le_of_lt hp2v⟩, hNe⟩
    exact ReachPlus.step hLeg1 (ReachPlus.step hLeg2 (ReachPlus.single hLeg3))

-- PILLAR 5B: Safety forms a downward-closed Independence Complex S(C)
-- (replacing the impossible pointwise Subobject Classifier χ : F → Ω).
theorem safe_downward_closed {α : Type} (C : Causet α) (F₁ F₂ : List (Link α))
    (hSub : ∀ e, e ∈ F₁ → e ∈ F₂) (hSafe₂ : IsSafe C F₂) : IsSafe C F₁ := by
  have hMono : ∀ {x y : α}, ReachPlus (extStep C F₁) x y → ReachPlus (extStep C F₂) x y := by
    intro x y h
    induction h with
    | single hStep =>
      cases hStep with
      | inl hC => exact ReachPlus.single (Or.inl hC)
      | inr hF => exact ReachPlus.single (Or.inr (hSub _ hF))
    | step hStep _ ih =>
      cases hStep with
      | inl hC => exact ReachPlus.step (Or.inl hC) ih
      | inr hF => exact ReachPlus.step (Or.inr (hSub _ hF)) ih
  intro hCTC
  rcases hCTC with ⟨x, hx⟩
  exact hSafe₂ ⟨x, hMono hx⟩

end Remedy


/-!
===============================================================================
  PART III: EXPANSION & REPLACEMENT ROADMAP (DROP-IN FOR LAMBDA-065 v2)
===============================================================================
  What to DELETE from the old `ftl_obstruction.py` / `SOLUTION.md`:
    1. Delete undirected `beta_1` as a CTC detector/counter (replace with
       `Z₁⁺(G)` positive circulation / Bellman-Ford / Tarjan SCC defect).
    2. Delete the broken "54% safe single unidirectional link" claim and fix
       the reflexive-edge bug that caused it (100% of single spacelike links
       are safe; test subsets of size `k ≥ 2`).
    3. Delete the tautological `probs[-1] >= probs[0]` density test; replace
       with an explicit comparison between:
         - Foliated / preferred-frame orientation (0% CTC at density 1.0), vs.
         - i.i.d. random orientation (CTC prob → 1 as `1 - n! / 2^{C(n,2)}`).
    4. Decouple Alcubierre NEC energy from causal cycle detection (and fix
       `E ~ -v_s^2 * R^2 * sigma` and `4x → 16x` scaling).

  Clean Lean 4 expansion hooks directly onto `ANA000000007.Remedy`:
    - HOOK 1 (Circuit Enumeration / Minimal Obstructions):
      Define `IsCircuit C F := HasCTC C F ∧ ∀ e ∈ F, IsSafe C (F.erase e)`
      and prove every circuit is a minimal directed cycle of FTL+causal legs.
    - HOOK 2 (Continuous-to-Discrete Bridge for ANA000000001):
      Connect `gerochTime` to `ANA000000001`'s `OrderConvex` site: global
      chronology protection holds iff the local time-function presheaf has
      vanishing Čech 1-cocycle obstruction on `Conv(C)`.
    - HOOK 3 (Multi-Bubble Everett Warp Spacetimes):
      Instantiate `universal_lorentz_boost_tolman_nogo` with two boosted
      causal cones (two Alcubierre bubbles) to unify Metric Deformation and
      Causal Category Obstruction without faking a single-bubble CTC.
    - HOOK 4 (Rust / Python Parity):
      Export Tarjan SCC count `|V| - |SCC(C ∪ F)|` (skeletal defect) and
      shortest directed positive-cycle witness `z ∈ Z₁⁺(C ∪ F) \ {0}`
      (certified by `boundary1 = 0 ∧ z ≥ 0 ∧ z ≠ 0`), replacing `beta_1`.
===============================================================================
-/

end ANA000000007
