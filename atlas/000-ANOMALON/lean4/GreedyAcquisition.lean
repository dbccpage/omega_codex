import Mathlib

/-!
# Greedy Acquisition with Prerequisites

Exact characterizations of when greedy acquisition is optimal over finite families
of buildable capability states:
1. Hereditary families (matroid exchange).
2. Accessible families without subset closure (strong exchange).
3. Nonnegative weights and bottleneck (largest single weight) objectives, with
   full class comparisons.
4. Upward-closed goals given by minimal obstructions and greedy removal (circuit
   elimination).
5. The `{0, 1}`-weight converse.
6. Explicit countermodels, degenerate cases, approximation ratio bounds via
   layerwise exchange deficiency, and a computable decision/witness procedure.
-/

namespace GreedyAcquisition

section CoreDefinitions

variable {U : Type*} [DecidableEq U]

/-- A family `L` is accessible when every nonempty member can lose an element
while staying in `L`. -/
def IsAccessible (L : Finset (Finset U)) : Prop :=
  ∀ X ∈ L, X.Nonempty → ∃ x ∈ X, X.erase x ∈ L

/-- A family `L` is hereditary (closed under subsets). -/
def IsHereditary (L : Finset (Finset U)) : Prop :=
  ∀ X ∈ L, ∀ Y : Finset U, Y ⊆ X → Y ∈ L

/-- A state `B` is complete when it is a `⊆`-maximal member of `L`. -/
def IsComplete (L : Finset (Finset U)) (B : Finset U) : Prop :=
  B ∈ L ∧ ∀ X ∈ L, B ⊆ X → X = B

/-- A state `X` is locally maximal when no single element can be added to `X`
while remaining in `L`. -/
def IsLocallyMaximal (L : Finset (Finset U)) (X : Finset U) : Prop :=
  X ∈ L ∧ ∀ x : U, x ∉ X → insert x X ∉ L

/-- Total weight of a subset `X` under `w : U → ℚ`. -/
def totalWeight (w : U → ℚ) (X : Finset U) : ℚ :=
  ∑ x ∈ X, w x

/-- Largest single weight (bottleneck weight) of a subset `X` under `w : U → ℚ`,
with `⊥` for the empty set. -/
def maxWeight (w : U → ℚ) (X : Finset U) : WithBot ℚ :=
  X.sup (fun x => (w x : WithBot ℚ))

/-- States reachable as prefixes of a greedy run under `w`, starting from `∅`
and repeatedly adding a feasible element of minimum weight (with arbitrary tie
breaking). -/
inductive GreedyPrefix (L : Finset (Finset U)) (w : U → ℚ) : Finset U → Prop
  | empty (h0 : ∅ ∈ L) : GreedyPrefix L w ∅
  | step {X : Finset U} {x : U}
      (hX : GreedyPrefix L w X)
      (hx_not : x ∉ X)
      (hx_mem : insert x X ∈ L)
      (hmin : ∀ y : U, y ∉ X → insert y X ∈ L → w x ≤ w y) :
      GreedyPrefix L w (insert x X)

/-- A terminal outcome of a greedy run under `w`. -/
def GreedyRun (L : Finset (Finset U)) (w : U → ℚ) (G : Finset U) : Prop :=
  GreedyPrefix L w G ∧ IsLocallyMaximal L G

/-- Every greedy run under `w` terminates in a complete state of least total weight. -/
def GreedyOptimalFor (L : Finset (Finset U)) (w : U → ℚ) : Prop :=
  ∀ G : Finset U, GreedyRun L w G →
    IsComplete L G ∧ ∀ B : Finset U, IsComplete L B → totalWeight w G ≤ totalWeight w B

/-- Greedy is sum-optimal for all rational weights. -/
def GreedyOptimal (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, GreedyOptimalFor L w

/-- Greedy is sum-optimal for all nonnegative rational weights. -/
def GreedyOptimalNonneg (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, (∀ u, 0 ≤ w u) → GreedyOptimalFor L w

/-- Greedy is sum-optimal for all `{0, 1}`-valued weights. -/
def GreedyOptimal01 (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, (∀ u, w u = 0 ∨ w u = 1) → GreedyOptimalFor L w

/-- Every greedy run under `w` terminates in a complete state of least bottleneck weight. -/
def GreedyBottleneckOptimalFor (L : Finset (Finset U)) (w : U → ℚ) : Prop :=
  ∀ G : Finset U, GreedyRun L w G →
    IsComplete L G ∧ ∀ B : Finset U, IsComplete L B → maxWeight w G ≤ maxWeight w B

/-- Greedy is bottleneck-optimal for all rational weights. -/
def GreedyBottleneckOptimal (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, GreedyBottleneckOptimalFor L w

/-- Greedy is bottleneck-optimal for all nonnegative rational weights. -/
def GreedyBottleneckOptimalNonneg (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, (∀ u, 0 ≤ w u) → GreedyBottleneckOptimalFor L w

/-- Greedy is bottleneck-optimal for all `{0, 1}`-valued weights. -/
def GreedyBottleneckOptimal01 (L : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, (∀ u, w u = 0 ∨ w u = 1) → GreedyBottleneckOptimalFor L w

/-- Matroid augmentation / exchange condition (Target 1). -/
def MatroidExchange (L : Finset (Finset U)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, X.card < Y.card → ∃ y ∈ Y \ X, insert y X ∈ L

/-- Greedoid definition: `∅ ∈ L` and augmentation between any two members of
different sizes. Included for comparing the greedy-optimal class with greedoids. -/
def IsGreedoid (L : Finset (Finset U)) : Prop :=
  ∅ ∈ L ∧ MatroidExchange L

/-- Exact combinatorial characterization of sum-optimal accessible families
without mention of weights or runs (Target 2). -/
def StrongExchange (L : Finset (Finset U)) : Prop :=
  (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) ∧
  (∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card) ∧
  (∀ A ∈ L, ∀ B ∈ L, IsComplete L B → A ⊆ B → ∀ x : U, x ∉ B → insert x A ∈ L →
    ∃ y ∈ B \ A, insert y A ∈ L ∧ insert x (B.erase y) ∈ L)

/-- Exact combinatorial characterization of bottleneck-optimal accessible families
without mention of weights or runs (Target 3). -/
def BottleneckAugmentation (L : Finset (Finset U)) : Prop :=
  (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) ∧
  (∀ A ∈ L, ¬ IsComplete L A → ∀ B ∈ L, IsComplete L B → ∃ x ∈ B \ A, insert x A ∈ L)

instance instDecidableIsAccessible (L : Finset (Finset U)) : Decidable (IsAccessible L) := by
  unfold IsAccessible; infer_instance

instance instDecidableIsComplete (L : Finset (Finset U)) (B : Finset U) :
    Decidable (IsComplete L B) := by
  unfold IsComplete; infer_instance

instance instDecidableIsLocallyMaximal [Fintype U] (L : Finset (Finset U)) (X : Finset U) :
    Decidable (IsLocallyMaximal L X) := by
  unfold IsLocallyMaximal; infer_instance

instance instDecidableMatroidExchange (L : Finset (Finset U)) :
    Decidable (MatroidExchange L) := by
  unfold MatroidExchange; infer_instance

instance instDecidableIsGreedoid (L : Finset (Finset U)) :
    Decidable (IsGreedoid L) := by
  unfold IsGreedoid; infer_instance

instance instDecidableStrongExchange [Fintype U] (L : Finset (Finset U)) :
    Decidable (StrongExchange L) := by
  unfold StrongExchange
  haveI : Decidable (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) := inferInstance
  haveI : Decidable (∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card) :=
    inferInstance
  haveI : Decidable (∀ A ∈ L, ∀ B ∈ L, IsComplete L B → A ⊆ B → ∀ x : U, x ∉ B → insert x A ∈ L →
      ∃ y ∈ B \ A, insert y A ∈ L ∧ insert x (B.erase y) ∈ L) := inferInstance
  infer_instance

instance instDecidableBottleneckAugmentation [Fintype U] (L : Finset (Finset U)) :
    Decidable (BottleneckAugmentation L) := by
  unfold BottleneckAugmentation
  haveI : Decidable (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) := inferInstance
  haveI : Decidable (∀ A ∈ L, ¬ IsComplete L A → ∀ B ∈ L, IsComplete L B →
      ∃ x ∈ B \ A, insert x A ∈ L) := inferInstance
  infer_instance

end CoreDefinitions

section BasicHelpers

variable {U : Type*} [DecidableEq U]

private lemma card_insert_eq {s : Finset U} {a : U} (ha : a ∉ s) :
    (insert a s).card = s.card + 1 := by
  have h := Finset.card_erase_add_one (s := insert a s) (a := a) (Finset.mem_insert_self a s)
  simpa [Finset.erase_insert ha] using h.symm

private lemma sum_eq_add_sum_erase (f : U → ℚ) {s : Finset U} {a : U} (ha : a ∈ s) :
    ∑ x ∈ s, f x = f a + ∑ x ∈ s.erase a, f x := by
  have h := Finset.sum_insert (f := f) (s := s.erase a) (a := a) (by simp)
  rwa [Finset.insert_erase ha] at h

private lemma card_sdiff_add_card_inter_eq (s t : Finset U) :
    (s \ t).card + (s ∩ t).card = s.card := by
  have hdisj : Disjoint (s \ t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hunion : (s \ t) ∪ (s ∩ t) = s := by
    ext x
    by_cases hx : x ∈ t <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_sdiff_add_eq {s t : Finset U} (h : t ⊆ s) :
    (s \ t).card + t.card = s.card := by
  have h1 := card_sdiff_add_card_inter_eq s t
  have h2 : s ∩ t = t := by
    ext x
    simp only [Finset.mem_inter, and_iff_right_iff_imp]
    exact fun hx => h hx
  rwa [h2] at h1

private lemma single_le_totalWeight {w : U → ℚ} (hw : ∀ u, 0 ≤ w u) {B : Finset U} {y : U}
    (hy : y ∈ B) : w y ≤ totalWeight w B := by
  unfold totalWeight
  rw [sum_eq_add_sum_erase w hy]
  have hnonneg : 0 ≤ ∑ x ∈ B.erase y, w x := Finset.sum_nonneg (fun u _ => hw u)
  linarith

private lemma totalWeight_mono {w : U → ℚ} (hw : ∀ u, 0 ≤ w u) {S T : Finset U}
    (hST : S ⊆ T) : totalWeight w S ≤ totalWeight w T := by
  unfold totalWeight
  have hdisj : Disjoint S (T \ S) := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    exact (Finset.mem_sdiff.mp hxs).2 hx
  have hunion : S ∪ (T \ S) = T := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx, hST hx]
    · simp [hx]
  rw [← hunion, Finset.sum_union hdisj]
  have hnonneg : 0 ≤ ∑ x ∈ T \ S, w x := Finset.sum_nonneg (fun u _ => hw u)
  linarith

private lemma totalWeight_const (c : ℚ) (X : Finset U) :
    totalWeight (fun _ => c) X = (X.card : ℚ) * c := by
  unfold totalWeight
  rw [Finset.sum_const, nsmul_eq_mul]

private lemma totalWeight_indicator_zero_one (Z A : Finset U) :
    totalWeight (fun u => if u ∈ A then (0 : ℚ) else 1) Z = ((Z \ A).card : ℚ) := by
  unfold totalWeight
  have hdisj : Disjoint (Z ∩ A) (Z \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (Z ∩ A) ∪ (Z \ A) = Z := by
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have h1 : ∑ x ∈ Z ∩ A, (if x ∈ A then (0 : ℚ) else 1) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [(Finset.mem_inter.mp hx).2]
  have h2 : ∑ x ∈ Z \ A, (if x ∈ A then (0 : ℚ) else 1) = ((Z \ A).card : ℚ) := by
    calc
      ∑ x ∈ Z \ A, (if x ∈ A then (0 : ℚ) else 1)
          = ∑ _x ∈ Z \ A, (1 : ℚ) := by
              apply Finset.sum_congr rfl
              intro x hx
              simp [(Finset.mem_sdiff.mp hx).2]
      _ = ((Z \ A).card : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2, zero_add]

private lemma totalWeight_three_level {B S G : Finset U} {x : U}
    (hSB : S ⊆ B) (hxB : x ∉ B) :
    totalWeight (fun u => if u ∈ B \ S then (0 : ℚ) else if u ∈ insert x S then 1 else 2) G +
      ((G ∩ (B \ S)).card : ℚ) =
      (G.card : ℚ) + ((G \ insert x B).card : ℚ) := by
  let w : U → ℚ := fun u => if u ∈ B \ S then (0 : ℚ) else if u ∈ insert x S then 1 else 2
  have hdisj12 : Disjoint (G ∩ (B \ S)) (G ∩ insert x S) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have huBS := (Finset.mem_inter.mp hu1).2
    have huXS := (Finset.mem_inter.mp hu2).2
    rcases Finset.mem_insert.mp huXS with rfl | huS
    · exact hxB (Finset.mem_sdiff.mp huBS).1
    · exact (Finset.mem_sdiff.mp huBS).2 huS
  have hdisj12_3 : Disjoint ((G ∩ (B \ S)) ∪ (G ∩ insert x S)) (G \ insert x B) := by
    rw [Finset.disjoint_left]
    intro u hu12 hu3
    have hu_not := (Finset.mem_sdiff.mp hu3).2
    rcases Finset.mem_union.mp hu12 with hu1 | hu2
    · exact hu_not (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).2).1)
    · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hu2).2 with hux | huS
      · rw [hux] at hu_not
        exact hu_not (Finset.mem_insert_self x B)
      · exact hu_not (Finset.mem_insert_of_mem (hSB huS))
  have hunion : ((G ∩ (B \ S)) ∪ (G ∩ insert x S)) ∪ (G \ insert x B) = G := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ((⟨hG, _⟩ | ⟨hG, _⟩) | ⟨hG, _⟩) <;> exact hG
    · intro hG
      by_cases hux : u = x
      · left; right; exact ⟨hG, Or.inl hux⟩
      · by_cases huB : u ∈ B
        · by_cases huS : u ∈ S
          · left; right; exact ⟨hG, Or.inr huS⟩
          · left; left; exact ⟨hG, huB, huS⟩
        · right; exact ⟨hG, by tauto⟩
  have hcard_nat :
      (G ∩ (B \ S)).card + (G ∩ insert x S).card + (G \ insert x B).card = G.card := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj12_3, hunion]
  have hsum : totalWeight w G =
      ((G ∩ insert x S).card : ℚ) + 2 * ((G \ insert x B).card : ℚ) := by
    unfold totalWeight
    conv_lhs => rw [← hunion, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
    have hs1 : ∑ u ∈ G ∩ (B \ S), w u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      dsimp only [w]
      rw [if_pos (Finset.mem_inter.mp hu).2]
    have hs2 : ∑ u ∈ G ∩ insert x S, w u = ((G ∩ insert x S).card : ℚ) := by
      calc
        ∑ u ∈ G ∩ insert x S, w u = ∑ _u ∈ G ∩ insert x S, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro u hu
          have huXS := (Finset.mem_inter.mp hu).2
          have hu_not_BS : u ∉ B \ S := by
            intro hBS
            rcases Finset.mem_insert.mp huXS with rfl | huS
            · exact hxB (Finset.mem_sdiff.mp hBS).1
            · exact (Finset.mem_sdiff.mp hBS).2 huS
          dsimp only [w]
          rw [if_neg hu_not_BS, if_pos huXS]
        _ = ((G ∩ insert x S).card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs3 : ∑ u ∈ G \ insert x B, w u = 2 * ((G \ insert x B).card : ℚ) := by
      calc
        ∑ u ∈ G \ insert x B, w u = ∑ _u ∈ G \ insert x B, (2 : ℚ) := by
          apply Finset.sum_congr rfl
          intro u hu
          have hu_not := (Finset.mem_sdiff.mp hu).2
          have hu_not_BS : u ∉ B \ S := fun hBS =>
            hu_not (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hBS).1)
          have hu_not_XS : u ∉ insert x S := by
            intro hXS
            rcases Finset.mem_insert.mp hXS with hux | huS
            · rw [hux] at hu_not
              exact hu_not (Finset.mem_insert_self x B)
            · exact hu_not (Finset.mem_insert_of_mem (hSB huS))
          dsimp only [w]
          rw [if_neg hu_not_BS, if_neg hu_not_XS]
        _ = 2 * ((G \ insert x B).card : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
    rw [hs1, hs2, hs3, zero_add]
  have hcard_q :
      ((G ∩ (B \ S)).card : ℚ) + ((G ∩ insert x S).card : ℚ) + ((G \ insert x B).card : ℚ) =
        (G.card : ℚ) := by
    exact_mod_cast hcard_nat
  change totalWeight w G + ((G ∩ (B \ S)).card : ℚ) = (G.card : ℚ) + ((G \ insert x B).card : ℚ)
  linarith

private lemma exists_erase_eq_of_subset_insert {G B : Finset U} {x : U}
    (hcard : G.card = B.card) (hxG : x ∈ G) (hxB : x ∉ B)
    (hsub : G ⊆ insert x B) :
    ∃ y ∈ B, G = insert x (B.erase y) := by
  have hGB : G \ B = {x} := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨huG, huB⟩
      rcases Finset.mem_insert.mp (hsub huG) with rfl | huB'
      · rfl
      · exact absurd huB' huB
    · rintro rfl
      exact ⟨hxG, hxB⟩
  have h1 := card_sdiff_add_card_inter_eq G B
  have h2 := card_sdiff_add_card_inter_eq B G
  rw [hGB, Finset.card_singleton] at h1
  rw [Finset.inter_comm] at h2
  have hBG_card : (B \ G).card = 1 := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (B \ G).card)
  have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
  have hyG : y ∉ G := (Finset.mem_sdiff.mp hy).2
  refine ⟨y, hyB, ?_⟩
  have hsub' : G ⊆ insert x (B.erase y) := by
    intro u huG
    rcases Finset.mem_insert.mp (hsub huG) with hux | huB
    · rw [hux]
      exact Finset.mem_insert_self x _
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨fun huy => hyG (huy ▸ huG), huB⟩
  have hx_not : x ∉ B.erase y := fun h => hxB (Finset.mem_of_mem_erase h)
  have hcard' : (insert x (B.erase y)).card = G.card := by
    rw [card_insert_eq hx_not, Finset.card_erase_add_one hyB, hcard]
  exact Finset.eq_of_subset_of_card_le hsub' (by omega)

lemma complete_imp_locallyMaximal {L : Finset (Finset U)} {B : Finset U}
    (hB : IsComplete L B) : IsLocallyMaximal L B := by
  refine ⟨hB.1, fun x hx hmem => ?_⟩
  have heq := hB.2 (insert x B) hmem (Finset.subset_insert x B)
  exact hx (heq ▸ Finset.mem_insert_self x B)

lemma hereditary_imp_accessible {L : Finset (Finset U)} (hher : IsHereditary L) :
    IsAccessible L := by
  intro X hX ⟨x, hx⟩
  exact ⟨x, hx, hher X hX (X.erase x) (Finset.erase_subset x X)⟩

lemma hereditary_locallyMaximal_imp_complete {L : Finset (Finset U)}
    (hher : IsHereditary L) {X : Finset U} (hloc : IsLocallyMaximal L X) :
    IsComplete L X := by
  refine ⟨hloc.1, fun Y hY hXY => ?_⟩
  by_contra hne
  have hss : ¬ Y ⊆ X := fun hYX => hne (Finset.Subset.antisymm hYX hXY)
  obtain ⟨y, hyY, hyX⟩ := Finset.not_subset.mp hss
  have hsub : insert y X ⊆ Y := Finset.insert_subset hyY hXY
  exact hloc.2 y hyX (hher Y hY (insert y X) hsub)

lemma greedyPrefix_mem {L : Finset (Finset U)} {w : U → ℚ} {X : Finset U}
    (h : GreedyPrefix L w X) : X ∈ L := by
  cases h with
  | empty h0 => exact h0
  | step _ _ hx_mem _ => exact hx_mem

lemma accessible_greedyPrefix_of_global_min {L : Finset (Finset U)} {w : U → ℚ}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) {X : Finset U} (hX : X ∈ L)
    (hmin : ∀ u ∈ X, ∀ v : U, w u ≤ w v) :
    GreedyPrefix L w X := by
  induction hn : X.card generalizing X with
  | zero =>
    have hXe : X = ∅ := Finset.card_eq_zero.mp hn
    subst hXe
    exact GreedyPrefix.empty h0
  | succ n ih =>
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hx_erase⟩ := hacc X hX hne
    have hcard_er : (X.erase x).card = n := by
      have := Finset.card_erase_add_one hx
      omega
    have hpref := ih hx_erase (fun u hu v => hmin u (Finset.mem_of_mem_erase hu) v) hcard_er
    have hstep := GreedyPrefix.step hpref (by simp : x ∉ X.erase x)
      (by rwa [Finset.insert_erase hx]) (fun y _ _ => hmin x hx y)
    rwa [Finset.insert_erase hx] at hstep

private lemma exists_min_on {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty)
    (f : α → ℚ) : ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert x t hx ih =>
    rcases Finset.eq_empty_or_nonempty t with rfl | ht
    · exact ⟨x, Finset.mem_insert_self x ∅, by simp⟩
    · obtain ⟨y, hy, hymin⟩ := ih ht
      rcases le_total (f x) (f y) with hxy | hyx
      · refine ⟨x, Finset.mem_insert_self x t, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact le_rfl
        · exact le_trans hxy (hymin b hbt)
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact hyx
        · exact hymin b hbt

lemma exists_complete_superset [Fintype U] {L : Finset (Finset U)} {X : Finset U} (hX : X ∈ L) :
    ∃ B, IsComplete L B ∧ X ⊆ B := by
  have haux : ∀ k : ℕ, ∀ Y ∈ L, Fintype.card U - Y.card ≤ k →
      ∃ B, IsComplete L B ∧ Y ⊆ B := by
    intro k
    induction k with
    | zero =>
      intro Y hY hle
      refine ⟨Y, ⟨hY, fun Z hZ hYZ => ?_⟩, Finset.Subset.refl Y⟩
      have hcardU : Y.card ≤ Fintype.card U := Finset.card_le_univ Y
      have hcardZ : Z.card ≤ Fintype.card U := Finset.card_le_univ Z
      exact (Finset.eq_of_subset_of_card_le hYZ (by omega)).symm
    | succ k ih =>
      intro Y hY hle
      by_cases hcomp : IsComplete L Y
      · exact ⟨Y, hcomp, Finset.Subset.refl Y⟩
      · have hex : ∃ Z ∈ L, Y ⊆ Z ∧ Z ≠ Y := by
          by_contra hall
          push_neg at hall
          exact hcomp ⟨hY, fun Z hZ hYZ => hall Z hZ hYZ⟩
        obtain ⟨Z, hZ, hYZ, hne⟩ := hex
        have hlt : Y.card < Z.card := by
          by_contra hge
          exact hne (Finset.eq_of_subset_of_card_le hYZ (by omega)).symm
        have hcardZ : Z.card ≤ Fintype.card U := Finset.card_le_univ Z
        obtain ⟨B, hB, hZB⟩ := ih Z hZ (by omega)
        exact ⟨B, hB, Finset.Subset.trans hYZ hZB⟩
  exact haux (Fintype.card U - X.card) X hX le_rfl

lemma greedyPrefix_extend_to_run [Fintype U] {L : Finset (Finset U)} {w : U → ℚ}
    {X : Finset U} (hX : GreedyPrefix L w X) :
    ∃ G, GreedyRun L w G ∧ X ⊆ G := by
  have haux : ∀ k : ℕ, ∀ Y, GreedyPrefix L w Y → Fintype.card U - Y.card ≤ k →
      ∃ G, GreedyRun L w G ∧ Y ⊆ G := by
    intro k
    induction k with
    | zero =>
      intro Y hY hle
      refine ⟨Y, ⟨hY, greedyPrefix_mem hY, fun x hx _ => ?_⟩, Finset.Subset.refl Y⟩
      have h1 := card_insert_eq hx
      have h2 := Finset.card_le_univ (insert x Y)
      have h3 := Finset.card_le_univ Y
      omega
    | succ k ih =>
      intro Y hY hle
      by_cases hloc : IsLocallyMaximal L Y
      · exact ⟨Y, ⟨hY, hloc⟩, Finset.Subset.refl Y⟩
      · let cand := Finset.univ.filter (fun x : U => x ∉ Y ∧ insert x Y ∈ L)
        have hne : cand.Nonempty := by
          by_contra hempty
          apply hloc
          refine ⟨greedyPrefix_mem hY, fun x hx hmem => ?_⟩
          have : x ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hmem⟩
          exact hempty ⟨x, this⟩
        obtain ⟨x, hx_cand, hmin⟩ := exists_min_on hne w
        have hx_not : x ∉ Y := (Finset.mem_filter.mp hx_cand).2.1
        have hx_mem : insert x Y ∈ L := (Finset.mem_filter.mp hx_cand).2.2
        have hstep : GreedyPrefix L w (insert x Y) :=
          GreedyPrefix.step hY hx_not hx_mem (fun y hy hmem =>
            hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hmem⟩))
        have hcard := card_insert_eq hx_not
        have hleU := Finset.card_le_univ (insert x Y)
        obtain ⟨G, hG, hsub⟩ := ih (insert x Y) hstep (by omega)
        exact ⟨G, hG, Finset.Subset.trans (Finset.subset_insert x Y) hsub⟩
  exact haux (Fintype.card U - X.card) X hX le_rfl

lemma exists_greedyRun [Fintype U] {L : Finset (Finset U)} {w : U → ℚ} (h0 : ∅ ∈ L) :
    ∃ G, GreedyRun L w G := by
  obtain ⟨G, hG, _⟩ := greedyPrefix_extend_to_run (GreedyPrefix.empty (w := w) h0)
  exact ⟨G, hG⟩

lemma accessible_chain {L : Finset (Finset U)} (hacc : IsAccessible L) :
    ∀ {Y : Finset U}, Y ∈ L →
      ∃ f : ℕ → Finset U, f 0 = ∅ ∧ f Y.card = Y ∧
        (∀ m ≤ Y.card, f m ∈ L ∧ (f m).card = m) ∧
        (∀ m < Y.card, ∃ d, d ∉ f m ∧ f (m + 1) = insert d (f m)) := by
  intro Y hY
  induction hn : Y.card generalizing Y with
  | zero =>
    have hYe : Y = ∅ := Finset.card_eq_zero.mp hn
    subst hYe
    refine ⟨fun _ => ∅, rfl, rfl, ?_, ?_⟩
    · intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨hY, by simp⟩
    · intro m hm; omega
  | succ n ih =>
    have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hx_erase⟩ := hacc Y hY hne
    have hcard_er : (Y.erase x).card = n := by
      have := Finset.card_erase_add_one hx
      omega
    obtain ⟨g, hg0, hgn, hgmem, hgstep⟩ := ih hx_erase hcard_er
    refine ⟨fun m => if m ≤ n then g m else Y, ?_, ?_, ?_, ?_⟩
    · simp [hg0]
    · simp
    · intro m hm
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte]
        exact hgmem m (by omega)
      · simp only [hmn, ↓reduceIte]
        have hmeq : m = n + 1 := by omega
        exact ⟨hY, by omega⟩
    · intro m hm
      by_cases hmn : m < n
      · have hm1 : m ≤ n := by omega
        have hm2 : m + 1 ≤ n := by omega
        simp only [hm1, hm2, ↓reduceIte]
        exact hgstep m (by omega)
      · have hmeq : m = n := by omega
        subst m
        have h1 : n ≤ n := le_rfl
        have h2 : ¬ n + 1 ≤ n := by omega
        simp only [h1, h2, ↓reduceIte, hgn]
        exact ⟨x, by simp, (Finset.insert_erase hx).symm⟩

end BasicHelpers

section Target2AndConverse

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Soundness of `StrongExchange`: every greedy run under any rational weight `w`
ends in a complete state of least total weight. -/
theorem strongExchange_imp_greedyOptimal {L : Finset (Finset U)}
    (hse : StrongExchange L) : GreedyOptimal L := by
  intro w G ⟨hGpref, hGloc⟩
  have hGcomp : IsComplete L G := hse.1 G (greedyPrefix_mem hGpref) hGloc
  refine ⟨hGcomp, ?_⟩
  have hopt_prefix : ∀ {X : Finset U}, GreedyPrefix L w X →
      ∀ B, IsComplete L B → ∃ B', IsComplete L B' ∧ X ⊆ B' ∧ totalWeight w B' ≤ totalWeight w B := by
    intro X hX
    induction hX with
    | empty _ =>
      intro B hB
      exact ⟨B, hB, Finset.empty_subset B, le_rfl⟩
    | @step X x hX hx_not hx_mem hmin ih =>
      intro B hB
      obtain ⟨B', hB'comp, hXB', hB'w⟩ := ih B hB
      by_cases hxB' : x ∈ B'
      · exact ⟨B', hB'comp, Finset.insert_subset hxB' hXB', hB'w⟩
      · obtain ⟨y, hy_sdiff, hy_ins, hswap_mem⟩ :=
          hse.2.2 X (greedyPrefix_mem hX) B' hB'comp.1 hB'comp hXB' x hxB' hx_mem
        have hyB' : y ∈ B' := (Finset.mem_sdiff.mp hy_sdiff).1
        have hyX : y ∉ X := (Finset.mem_sdiff.mp hy_sdiff).2
        let B'' := insert x (B'.erase y)
        have hB''card : B''.card = B'.card := by
          have hx_not_er : x ∉ B'.erase y := fun h => hxB' (Finset.mem_of_mem_erase h)
          rw [card_insert_eq hx_not_er, Finset.card_erase_add_one hyB']
        have hB''comp : IsComplete L B'' := by
          obtain ⟨C, hCcomp, hB''C⟩ := exists_complete_superset hswap_mem
          have hcard_eq := hse.2.1 C hCcomp.1 B' hB'comp.1 hCcomp hB'comp
          have hCeq : B'' = C := Finset.eq_of_subset_of_card_le hB''C (by omega)
          rwa [hCeq]
        have hsub : insert x X ⊆ B'' := by
          intro u hu
          rcases Finset.mem_insert.mp hu with hux | huX
          · rw [hux]
            exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun huy => hyX (huy ▸ huX), hXB' huX⟩)
        have hwxy : w x ≤ w y := hmin y hyX hy_ins
        have hwB'' : totalWeight w B'' ≤ totalWeight w B' := by
          have hx_not_er : x ∉ B'.erase y := fun h => hxB' (Finset.mem_of_mem_erase h)
          unfold totalWeight
          change ∑ u ∈ insert x (B'.erase y), w u ≤ ∑ u ∈ B', w u
          rw [Finset.sum_insert hx_not_er, sum_eq_add_sum_erase w hyB']
          linarith
        exact ⟨B'', hB''comp, hsub, le_trans hwB'' hB'w⟩
  intro B hB
  obtain ⟨B', hB'comp, hGB', hB'w⟩ := hopt_prefix hGpref B hB
  have hGB'eq : B' = G := hGcomp.2 B' hB'comp.1 hGB'
  rwa [← hGB'eq]

/-- Completeness from `{0, 1}` weights alone: if greedy is optimal for every
`{0, 1}` weight on an accessible family `L` containing `∅`, then `StrongExchange L`
holds. -/
theorem accessible_greedyOptimal01_imp_strongExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) (h01 : GreedyOptimal01 L) :
    StrongExchange L := by
  have hloc : ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X := by
    intro X hX hXloc
    let w : U → ℚ := fun _ => 0
    have hpref := accessible_greedyPrefix_of_global_min (w := w) h0 hacc hX (fun _ _ _ => le_rfl)
    exact (h01 w (fun _ => Or.inl rfl) X ⟨hpref, hXloc⟩).1
  have hcard : ∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card := by
    intro B₁ _ B₂ _ hB₁ hB₂
    let w : U → ℚ := fun _ => 1
    have hrun1 : GreedyRun L w B₁ :=
      ⟨accessible_greedyPrefix_of_global_min (w := w) h0 hacc hB₁.1 (fun _ _ _ => le_rfl),
       complete_imp_locallyMaximal hB₁⟩
    have hrun2 : GreedyRun L w B₂ :=
      ⟨accessible_greedyPrefix_of_global_min (w := w) h0 hacc hB₂.1 (fun _ _ _ => le_rfl),
       complete_imp_locallyMaximal hB₂⟩
    have hle1 := (h01 w (fun _ => Or.inr rfl) B₁ hrun1).2 B₂ hB₂
    have hle2 := (h01 w (fun _ => Or.inr rfl) B₂ hrun2).2 B₁ hB₁
    rw [totalWeight_const, totalWeight_const, mul_one, mul_one] at hle1 hle2
    have hq : (B₁.card : ℚ) = (B₂.card : ℚ) := le_antisymm hle1 hle2
    exact_mod_cast hq
  refine ⟨hloc, hcard, ?_⟩
  intro A hA B _ hB hAB x hxB hxA_mem
  by_contra hno
  push_neg at hno
  let S : Finset U := B.filter (fun y => y ∉ A ∧ insert y A ∈ L)
  let w₁ : U → ℚ := fun u => if u ∈ B \ S then 0 else 1
  let w₂ : U → ℚ := fun u => if u ∈ insert x B then 0 else 1
  have hw₁01 : ∀ u, w₁ u = 0 ∨ w₁ u = 1 := fun u => by
    dsimp [w₁]; split_ifs <;> simp
  have hw₂01 : ∀ u, w₂ u = 0 ∨ w₂ u = 1 := fun u => by
    dsimp [w₂]; split_ifs <;> simp
  have hAS : A ⊆ B \ S := by
    intro u huA
    refine Finset.mem_sdiff.mpr ⟨hAB huA, fun huS => ?_⟩
    exact (Finset.mem_filter.mp huS).2.1 huA
  have hpref1_A : GreedyPrefix L w₁ A :=
    accessible_greedyPrefix_of_global_min h0 hacc hA (fun u huA v => by
      have : w₁ u = 0 := by dsimp only [w₁]; rw [if_pos (hAS huA)]
      rw [this]
      dsimp only [w₁]; split_ifs <;> norm_num)
  have hxA : x ∉ A := fun h => hxB (hAB h)
  have hpref1_xA : GreedyPrefix L w₁ (insert x A) := by
    apply GreedyPrefix.step hpref1_A hxA hxA_mem
    intro y hyA hy_mem
    have hy_not_BS : y ∉ B \ S := by
      intro hyBS
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hyBS).1
      have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hyB, hyA, hy_mem⟩
      exact (Finset.mem_sdiff.mp hyBS).2 hyS
    have hx_not_BS : x ∉ B \ S := fun hxBS => hxB (Finset.mem_sdiff.mp hxBS).1
    dsimp only [w₁]
    rw [if_neg hx_not_BS, if_neg hy_not_BS]
  have hpref2_xA : GreedyPrefix L w₂ (insert x A) :=
    accessible_greedyPrefix_of_global_min h0 hacc hxA_mem (fun u hu v => by
      have hu_in : u ∈ insert x B := by
        rcases Finset.mem_insert.mp hu with hux | huA
        · rw [hux]; exact Finset.mem_insert_self x B
        · exact Finset.mem_insert_of_mem (hAB huA)
      have : w₂ u = 0 := by dsimp only [w₂]; rw [if_pos hu_in]
      rw [this]
      dsimp only [w₂]; split_ifs <;> norm_num)
  have hloc_contra : ∀ X : Finset U,
      GreedyPrefix L w₁ X → IsLocallyMaximal L X →
      insert x A ⊆ X → X ⊆ insert x B → False := by
    intro X hX1 hXloc hsub1 hsub2
    have hXcomp := (h01 w₁ hw₁01 X ⟨hX1, hXloc⟩).1
    have hXw := (h01 w₁ hw₁01 X ⟨hX1, hXloc⟩).2 B hB
    have hXcard := hcard X hXcomp.1 B hB.1 hXcomp hB
    rw [totalWeight_indicator_zero_one, totalWeight_indicator_zero_one] at hXw
    have hXw_nat : (X \ (B \ S)).card ≤ (B \ (B \ S)).card := by exact_mod_cast hXw
    have h1 := card_sdiff_add_card_inter_eq X (B \ S)
    have h2 := card_sdiff_add_card_inter_eq B (B \ S)
    have hB_inter : B ∩ (B \ S) = B \ S := by
      ext u; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hB_inter] at h2
    have hBS_sub : B \ S ⊆ X := by
      have hle_inter : (B \ S).card ≤ (X ∩ (B \ S)).card := by omega
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle_inter
      intro u hu
      have : u ∈ X ∩ (B \ S) := heq.symm ▸ hu
      exact (Finset.mem_inter.mp this).1
    obtain ⟨y, hyB, hXeq⟩ := exists_erase_eq_of_subset_insert hXcard
      (hsub1 (Finset.mem_insert_self x A)) hxB hsub2
    have hy_not_X : y ∉ X := by
      rw [hXeq]
      intro hy_in
      rcases Finset.mem_insert.mp hy_in with hyx | hy_er
      · exact hxB (hyx ▸ hyB)
      · exact (Finset.mem_erase.mp hy_er).1 rfl
    have hyS : y ∈ S := by
      by_contra hyS'
      exact hy_not_X (hBS_sub (Finset.mem_sdiff.mpr ⟨hyB, hyS'⟩))
    have hy_mem : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hyB, (Finset.mem_filter.mp hyS).2.1⟩
    exact hno y hy_mem (Finset.mem_filter.mp hyS).2.2 (hXeq ▸ hXcomp.1)
  have hwalk : ∀ k : ℕ, ∀ X : Finset U,
      GreedyPrefix L w₁ X → GreedyPrefix L w₂ X →
      insert x A ⊆ X → X ⊆ insert x B →
      Fintype.card U - X.card ≤ k → False := by
    intro k
    induction k with
    | zero =>
      intro X hX1 _ hsub1 hsub2 hle
      have hXloc : IsLocallyMaximal L X := by
        refine ⟨greedyPrefix_mem hX1, fun u hu _ => ?_⟩
        have := card_insert_eq hu
        have := Finset.card_le_univ (insert u X)
        have := Finset.card_le_univ X
        omega
      exact hloc_contra X hX1 hXloc hsub1 hsub2
    | succ k ih =>
      intro X hX1 hX2 hsub1 hsub2 hle
      by_cases hXloc : IsLocallyMaximal L X
      · exact hloc_contra X hX1 hXloc hsub1 hsub2
      · by_cases hBS_ext : ∃ u ∈ B \ S, u ∉ X ∧ insert u X ∈ L
        · obtain ⟨u, huBS, huX, hu_mem⟩ := hBS_ext
          have hu_in : u ∈ insert x B := Finset.mem_insert_of_mem (Finset.mem_sdiff.mp huBS).1
          have hX1' : GreedyPrefix L w₁ (insert u X) :=
            GreedyPrefix.step hX1 huX hu_mem (fun v _ _ => by
              simp only [w₁, huBS, ↓reduceIte]; split_ifs <;> norm_num)
          have hX2' : GreedyPrefix L w₂ (insert u X) :=
            GreedyPrefix.step hX2 huX hu_mem (fun v _ _ => by
              simp only [w₂, hu_in, ↓reduceIte]; split_ifs <;> norm_num)
          have hcard' := card_insert_eq huX
          have hleU := Finset.card_le_univ (insert u X)
          exact ih (insert u X) hX1' hX2'
            (Finset.Subset.trans hsub1 (Finset.subset_insert u X))
            (Finset.insert_subset hu_in hsub2) (by omega)
        · push_neg at hBS_ext
          by_cases hBx_ext : ∃ u ∈ insert x B, u ∉ X ∧ insert u X ∈ L
          · obtain ⟨u, huBx, huX, hu_mem⟩ := hBx_ext
            have hX1' : GreedyPrefix L w₁ (insert u X) :=
              GreedyPrefix.step hX1 huX hu_mem (fun v hvX hv_mem => by
                have hv_not_BS : v ∉ B \ S := fun hvBS => hBS_ext v hvBS hvX hv_mem
                have hu_not_BS : u ∉ B \ S := fun huBS => hBS_ext u huBS huX hu_mem
                dsimp only [w₁]; rw [if_neg hu_not_BS, if_neg hv_not_BS])
            have hX2' : GreedyPrefix L w₂ (insert u X) :=
              GreedyPrefix.step hX2 huX hu_mem (fun v _ _ => by
                simp only [w₂, huBx, ↓reduceIte]; split_ifs <;> norm_num)
            have hcard' := card_insert_eq huX
            have hleU := Finset.card_le_univ (insert u X)
            exact ih (insert u X) hX1' hX2'
              (Finset.Subset.trans hsub1 (Finset.subset_insert u X))
              (Finset.insert_subset huBx hsub2) (by omega)
          · push_neg at hBx_ext
            have hex : ∃ z, z ∉ X ∧ insert z X ∈ L := by
              by_contra hall
              push_neg at hall
              exact hXloc ⟨greedyPrefix_mem hX2, hall⟩
            obtain ⟨z, hzX, hz_mem⟩ := hex
            have hz_not_Bx : z ∉ insert x B := fun hzBx => hBx_ext z hzBx hzX hz_mem
            have hX2' : GreedyPrefix L w₂ (insert z X) :=
              GreedyPrefix.step hX2 hzX hz_mem (fun v hvX hv_mem => by
                have hv_not_Bx : v ∉ insert x B := fun hvBx => hBx_ext v hvBx hvX hv_mem
                dsimp only [w₂]; rw [if_neg hz_not_Bx, if_neg hv_not_Bx])
            obtain ⟨G, hGrun, hzG_sub⟩ := greedyPrefix_extend_to_run hX2'
            have hGw := (h01 w₂ hw₂01 G hGrun).2 B hB
            have hBw : totalWeight w₂ B = 0 := by
              rw [totalWeight_indicator_zero_one,
                  Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert x B)]
              simp
            have hGz : (1 : ℚ) ≤ totalWeight w₂ G := by
              have hnonneg : ∀ u, 0 ≤ w₂ u := fun u => by dsimp [w₂]; split_ifs <;> norm_num
              have h1 := single_le_totalWeight hnonneg (hzG_sub (Finset.mem_insert_self z X))
              dsimp only [w₂] at h1
              rw [if_neg hz_not_Bx] at h1
              exact h1
            linarith
  exact hwalk (Fintype.card U - (insert x A).card) (insert x A) hpref1_xA hpref2_xA
    (Finset.Subset.refl _) (Finset.insert_subset (Finset.mem_insert_self x B)
      (Finset.Subset.trans hAB (Finset.subset_insert x B))) le_rfl

/-- Target 2: Exact characterization of sum-optimal accessible families without
mention of weights or runs. -/
theorem accessible_greedyOptimal_iff_strongExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyOptimal L ↔ StrongExchange L :=
  ⟨fun h => accessible_greedyOptimal01_imp_strongExchange h0 hacc (fun w _ => h w),
   strongExchange_imp_greedyOptimal⟩

/-- Target 3 (nonnegative weights): Nonnegative weights give the exact same class
as all rational weights. -/
theorem accessible_greedyOptimalNonneg_iff_strongExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyOptimalNonneg L ↔ StrongExchange L :=
  ⟨fun h => accessible_greedyOptimal01_imp_strongExchange h0 hacc (fun w hw =>
      h w (fun u => by rcases hw u with h0 | h1 <;> linarith)),
   fun h w _ => strongExchange_imp_greedyOptimal h w⟩

/-- Converse: On any accessible family containing `∅`, greedy optimality on `{0, 1}`
weights is equivalent to greedy optimality on all rational weights. -/
theorem accessible_greedyOptimal01_iff_greedyOptimal {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyOptimal01 L ↔ GreedyOptimal L :=
  ⟨fun h => strongExchange_imp_greedyOptimal
      (accessible_greedyOptimal01_imp_strongExchange h0 hacc h),
   fun h w _ => h w⟩

end Target2AndConverse

section Target1Hereditary

variable {U : Type*} [Fintype U] [DecidableEq U]

lemma hereditary_matroidExchange_imp_strongExchange {L : Finset (Finset U)}
    (hher : IsHereditary L) (hmat : MatroidExchange L) : StrongExchange L := by
  have hloc : ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X :=
    fun _ _ hXloc => hereditary_locallyMaximal_imp_complete hher hXloc
  have hcard : ∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card := by
    intro B₁ hB₁mem B₂ hB₂mem hB₁ hB₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨y, hy, hy_mem⟩ := hmat B₁ hB₁mem B₂ hB₂mem hlt
      exact (complete_imp_locallyMaximal hB₁).2 y (Finset.mem_sdiff.mp hy).2 hy_mem
    · obtain ⟨y, hy, hy_mem⟩ := hmat B₂ hB₂mem B₁ hB₁mem hgt
      exact (complete_imp_locallyMaximal hB₂).2 y (Finset.mem_sdiff.mp hy).2 hy_mem
  refine ⟨hloc, hcard, ?_⟩
  intro A _ B hBmem hB hAB x hxB hxA_mem
  have haug : ∀ k : ℕ, ∀ X ∈ L, insert x A ⊆ X → X ⊆ insert x B →
      B.card - X.card ≤ k → ∃ Z ∈ L, insert x A ⊆ Z ∧ Z ⊆ insert x B ∧ Z.card = B.card := by
    intro k
    induction k with
    | zero =>
      intro X hX hsub1 hsub2 hle
      have hcard_le : X.card ≤ B.card := by
        obtain ⟨C, hCcomp, hXC⟩ := exists_complete_superset hX
        have := hcard C hCcomp.1 B hBmem hCcomp hB
        exact le_trans (Finset.card_le_card hXC) (by omega)
      exact ⟨X, hX, hsub1, hsub2, by omega⟩
    | succ k ih =>
      intro X hX hsub1 hsub2 hle
      by_cases hlt : X.card < B.card
      · obtain ⟨u, hu, hu_mem⟩ := hmat X hX B hBmem hlt
        have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
        have huX : u ∉ X := (Finset.mem_sdiff.mp hu).2
        have hcard' := card_insert_eq huX
        exact ih (insert u X) hu_mem
          (Finset.Subset.trans hsub1 (Finset.subset_insert u X))
          (Finset.insert_subset (Finset.mem_insert_of_mem huB) hsub2) (by omega)
      · have hcard_le : X.card ≤ B.card := by
          obtain ⟨C, hCcomp, hXC⟩ := exists_complete_superset hX
          have := hcard C hCcomp.1 B hBmem hCcomp hB
          exact le_trans (Finset.card_le_card hXC) (by omega)
        exact ⟨X, hX, hsub1, hsub2, by omega⟩
  obtain ⟨Z, hZ, hsub1, hsub2, hZcard⟩ :=
    haug (B.card - (insert x A).card) (insert x A) hxA_mem (Finset.Subset.refl _)
      (Finset.insert_subset (Finset.mem_insert_self x B)
        (Finset.Subset.trans hAB (Finset.subset_insert x B))) le_rfl
  obtain ⟨y, hyB, hZeq⟩ := exists_erase_eq_of_subset_insert hZcard
    (hsub1 (Finset.mem_insert_self x A)) hxB hsub2
  have hyA : y ∉ A := by
    intro hyA'
    have hyZ : y ∈ Z := hsub1 (Finset.mem_insert_of_mem hyA')
    rw [hZeq] at hyZ
    rcases Finset.mem_insert.mp hyZ with rfl | hy_er
    · exact hxB hyB
    · exact (Finset.mem_erase.mp hy_er).1 rfl
  refine ⟨y, Finset.mem_sdiff.mpr ⟨hyB, hyA⟩, ?_, hZeq ▸ hZ⟩
  exact hher B hBmem (insert y A) (Finset.insert_subset hyB hAB)

lemma hereditary_greedyOptimal_imp_matroidExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hher : IsHereditary L) (hopt : GreedyOptimal L) : MatroidExchange L := by
  have hacc := hereditary_imp_accessible hher
  have hse := (accessible_greedyOptimal_iff_strongExchange h0 hacc).mp hopt
  intro X hX Y hY hlt
  by_contra hno
  push_neg at hno
  let w : U → ℚ := fun u => if u ∈ X ∪ Y then 0 else 1
  have hpref : GreedyPrefix L w X :=
    accessible_greedyPrefix_of_global_min h0 hacc hX (fun u huX v => by
      have : w u = 0 := by simp [w, huX]
      rw [this]; dsimp [w]; split_ifs <;> norm_num)
  obtain ⟨G, hGrun, hXG⟩ := greedyPrefix_extend_to_run hpref
  have hGcomp := (hopt w G hGrun).1
  obtain ⟨B, hBcomp, hYB⟩ := exists_complete_superset hY
  have hcard_eq := hse.2.1 G hGcomp.1 B hBcomp.1 hGcomp hBcomp
  have hGw := (hopt w G hGrun).2 B hBcomp
  rw [totalWeight_indicator_zero_one, totalWeight_indicator_zero_one] at hGw
  have hG_sdiff : G \ (X ∪ Y) = G \ X := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨huG, huX, _⟩; exact ⟨huG, huX⟩
    · rintro ⟨huG, huX⟩
      refine ⟨huG, huX, fun huY => ?_⟩
      have hsub : insert u X ⊆ G := Finset.insert_subset huG hXG
      exact hno u (Finset.mem_sdiff.mpr ⟨huY, huX⟩) (hher G hGcomp.1 (insert u X) hsub)
  rw [hG_sdiff] at hGw
  have hB_sdiff_sub : B \ (X ∪ Y) ⊆ B \ Y := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hu ⊢
    exact ⟨hu.1, hu.2.2⟩
  have hB_le : (B \ (X ∪ Y)).card ≤ (B \ Y).card := Finset.card_le_card hB_sdiff_sub
  have h1 := card_sdiff_add_eq hXG
  have h2 := card_sdiff_add_eq hYB
  have hGw_nat : (G \ X).card ≤ (B \ (X ∪ Y)).card := by exact_mod_cast hGw
  omega

/-- Target 1: For hereditary families containing `∅`, greedy optimality holds
if and only if `L` satisfies the matroid exchange axiom. -/
theorem hereditary_greedyOptimal_iff_matroidExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hher : IsHereditary L) :
    GreedyOptimal L ↔ MatroidExchange L :=
  ⟨hereditary_greedyOptimal_imp_matroidExchange h0 hher,
   fun hmat => strongExchange_imp_greedyOptimal
     (hereditary_matroidExchange_imp_strongExchange hher hmat)⟩

end Target1Hereditary

section Target3BottleneckAndComparison

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Soundness of `BottleneckAugmentation`: every greedy run under any rational weight
ends in a complete state of least bottleneck weight. -/
theorem bottleneckAugmentation_imp_greedyBottleneckOptimal {L : Finset (Finset U)}
    (hba : BottleneckAugmentation L) : GreedyBottleneckOptimal L := by
  intro w G ⟨hGpref, hGloc⟩
  have hGcomp := hba.1 G (greedyPrefix_mem hGpref) hGloc
  refine ⟨hGcomp, fun B hB => ?_⟩
  have hpref_le : ∀ {X : Finset U}, GreedyPrefix L w X → maxWeight w X ≤ maxWeight w B := by
    intro X hX
    induction hX with
    | empty _ =>
      unfold maxWeight
      rw [Finset.sup_empty]
      exact bot_le
    | @step X x hX hx_not hx_mem hmin ih =>
      unfold maxWeight at ih ⊢
      rw [Finset.sup_insert]
      refine sup_le ?_ ih
      have hnc : ¬ IsComplete L X := by
        intro hXc
        have heq := hXc.2 (insert x X) hx_mem (Finset.subset_insert x X)
        exact hx_not (heq ▸ Finset.mem_insert_self x X)
      obtain ⟨y, hy_sdiff, hy_mem⟩ := hba.2 X (greedyPrefix_mem hX) hnc B hB.1 hB
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hy_sdiff).1
      have hyX : y ∉ X := (Finset.mem_sdiff.mp hy_sdiff).2
      have hwxy : (w x : WithBot ℚ) ≤ (w y : WithBot ℚ) :=
        WithBot.coe_le_coe.mpr (hmin y hyX hy_mem)
      exact le_trans hwxy (Finset.le_sup (f := fun u => (w u : WithBot ℚ)) hyB)
  exact hpref_le hGpref

/-- Completeness of `BottleneckAugmentation` from `{0, 1}` weights alone. -/
theorem accessible_greedyBottleneckOptimal01_imp_bottleneckAugmentation {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) (h01 : GreedyBottleneckOptimal01 L) :
    BottleneckAugmentation L := by
  have hloc : ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X := by
    intro X hX hXloc
    let w : U → ℚ := fun _ => 0
    have hpref := accessible_greedyPrefix_of_global_min (w := w) h0 hacc hX (fun _ _ _ => le_rfl)
    exact (h01 w (fun _ => Or.inl rfl) X ⟨hpref, hXloc⟩).1
  refine ⟨hloc, ?_⟩
  intro A hA hnc B _ hB
  by_contra hno
  push_neg at hno
  let w : U → ℚ := fun u => if u ∈ A ∪ B then 0 else 1
  have hw01 : ∀ u, w u = 0 ∨ w u = 1 := fun u => by dsimp [w]; split_ifs <;> simp
  have hprefA : GreedyPrefix L w A :=
    accessible_greedyPrefix_of_global_min h0 hacc hA (fun u huA v => by
      have : w u = 0 := by dsimp only [w]; rw [if_pos (Finset.mem_union_left B huA)]
      rw [this]; dsimp only [w]; split_ifs <;> norm_num)
  have hnotloc : ¬ IsLocallyMaximal L A := fun hAloc => hnc (hloc A hA hAloc)
  have hex : ∃ z, z ∉ A ∧ insert z A ∈ L := by
    by_contra hall
    push_neg at hall
    exact hnotloc ⟨hA, hall⟩
  obtain ⟨z, hzA, hz_mem⟩ := hex
  have hz_not_AB : z ∉ A ∪ B := by
    intro hzAB
    rcases Finset.mem_union.mp hzAB with hzA' | hzB
    · exact hzA hzA'
    · exact hno z (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩) hz_mem
  have hprefz : GreedyPrefix L w (insert z A) :=
    GreedyPrefix.step hprefA hzA hz_mem (fun y hyA hy_mem => by
      have hy_not_AB : y ∉ A ∪ B := by
        intro hyAB
        rcases Finset.mem_union.mp hyAB with hyA' | hyB
        · exact hyA hyA'
        · exact hno y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩) hy_mem
      dsimp only [w]; rw [if_neg hz_not_AB, if_neg hy_not_AB])
  obtain ⟨G, hGrun, hzG⟩ := greedyPrefix_extend_to_run hprefz
  have hle := (h01 w hw01 G hGrun).2 B hB
  have h1 : ((1 : ℚ) : WithBot ℚ) ≤ maxWeight w G := by
    have hzw : w z = 1 := by dsimp only [w]; rw [if_neg hz_not_AB]
    rw [← hzw]
    exact Finset.le_sup (f := fun u => (w u : WithBot ℚ)) (hzG (Finset.mem_insert_self z A))
  have h2 : maxWeight w B ≤ ((0 : ℚ) : WithBot ℚ) := by
    unfold maxWeight
    rw [Finset.sup_le_iff]
    intro b hb
    have hbw : w b = 0 := by simp [w, hb]
    simp [hbw]
  have h10 : ((1 : ℚ) : WithBot ℚ) ≤ ((0 : ℚ) : WithBot ℚ) := le_trans h1 (le_trans hle h2)
  have h10q : (1 : ℚ) ≤ 0 := WithBot.coe_le_coe.mp h10
  linarith

/-- Target 3 (bottleneck objective, all rational weights). -/
theorem accessible_greedyBottleneckOptimal_iff_bottleneckAugmentation {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyBottleneckOptimal L ↔ BottleneckAugmentation L :=
  ⟨fun h => accessible_greedyBottleneckOptimal01_imp_bottleneckAugmentation h0 hacc (fun w _ => h w),
   bottleneckAugmentation_imp_greedyBottleneckOptimal⟩

/-- Target 3 (bottleneck objective, nonnegative rational weights). -/
theorem accessible_greedyBottleneckOptimalNonneg_iff_bottleneckAugmentation {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyBottleneckOptimalNonneg L ↔ BottleneckAugmentation L :=
  ⟨fun h => accessible_greedyBottleneckOptimal01_imp_bottleneckAugmentation h0 hacc
      (fun w hw => h w (fun u => by rcases hw u with h0 | h1 <;> linarith)),
   fun h w _ => bottleneckAugmentation_imp_greedyBottleneckOptimal h w⟩

/-- Target 3 (bottleneck objective, `{0, 1}` weights). -/
theorem accessible_greedyBottleneckOptimal01_iff_bottleneckAugmentation {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyBottleneckOptimal01 L ↔ BottleneckAugmentation L :=
  ⟨accessible_greedyBottleneckOptimal01_imp_bottleneckAugmentation h0 hacc,
   fun h w _ => bottleneckAugmentation_imp_greedyBottleneckOptimal h w⟩

/-- Helper: under `BottleneckAugmentation`, any `Y ∈ L` can be extended to a
complete state using only elements from a given complete state `B`. -/
lemma extend_inside_bottleneck {L : Finset (Finset U)} (hba : BottleneckAugmentation L)
    {Y B : Finset U} (hY : Y ∈ L) (hB : IsComplete L B) :
    ∃ B', IsComplete L B' ∧ Y ⊆ B' ∧ B' ⊆ Y ∪ B := by
  have haux : ∀ k : ℕ, ∀ Z ∈ L, Z ⊆ Y ∪ B → Fintype.card U - Z.card ≤ k →
      ∃ B', IsComplete L B' ∧ Z ⊆ B' ∧ B' ⊆ Y ∪ B := by
    intro k
    induction k with
    | zero =>
      intro Z hZ hZsub hle
      have hZloc : IsLocallyMaximal L Z := by
        refine ⟨hZ, fun x hx _ => ?_⟩
        have := card_insert_eq hx
        have := Finset.card_le_univ (insert x Z)
        have := Finset.card_le_univ Z
        omega
      exact ⟨Z, hba.1 Z hZ hZloc, Finset.Subset.refl Z, hZsub⟩
    | succ k ih =>
      intro Z hZ hZsub hle
      by_cases hZc : IsComplete L Z
      · exact ⟨Z, hZc, Finset.Subset.refl Z, hZsub⟩
      · obtain ⟨x, hx, hx_mem⟩ := hba.2 Z hZ hZc B hB.1 hB
        have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
        have hxZ : x ∉ Z := (Finset.mem_sdiff.mp hx).2
        have hcard' := card_insert_eq hxZ
        have hleU := Finset.card_le_univ (insert x Z)
        obtain ⟨B', hB', hsub1, hsub2⟩ := ih (insert x Z) hx_mem
          (Finset.insert_subset (Finset.mem_union_right Y hxB) hZsub) (by omega)
        exact ⟨B', hB', Finset.Subset.trans (Finset.subset_insert x Z) hsub1, hsub2⟩
  exact haux (Fintype.card U - Y.card) Y hY Finset.subset_union_left le_rfl

/-- Under `BottleneckAugmentation` on an accessible family, all complete states
have the same cardinality. -/
theorem bottleneckAugmentation_equal_card {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L)
    {B₁ B₂ : Finset U} (hB₁ : IsComplete L B₁) (hB₂ : IsComplete L B₂) :
    B₁.card = B₂.card := by
  have hno_lt : ∀ C₁ C₂, IsComplete L C₁ → IsComplete L C₂ → ¬ C₁.card < C₂.card := by
    intro C₁ C₂ hC₁ hC₂ hlt
    obtain ⟨f, hf0, hfk, hfmem, hfstep⟩ := accessible_chain hacc hC₂.1
    have hdesc : ∀ t m, m + t = C₂.card →
        ∀ D, IsComplete L D → D.card < C₂.card → f m ⊆ D → False := by
      intro t
      induction t with
      | zero =>
        intro m hm D _ hDlt hfmD
        have hmeq : m = C₂.card := by omega
        subst hmeq
        rw [hfk] at hfmD
        have := Finset.card_le_card hfmD
        omega
      | succ t ih =>
        intro m hm D hD hDlt hfmD
        obtain ⟨d, hdn, hfsucc⟩ := hfstep m (by omega)
        by_cases hdD : d ∈ D
        · exact ih (m + 1) (by omega) D hD hDlt (by rw [hfsucc]; exact Finset.insert_subset hdD hfmD)
        · have hfm1_mem : f (m + 1) ∈ L := (hfmem (m + 1) (by omega)).1
          obtain ⟨D', hD', hsub1, hsub2⟩ := extend_inside_bottleneck hba hfm1_mem hD
          have hsub_ins : D' ⊆ insert d D := by
            intro u hu
            rcases Finset.mem_union.mp (hsub2 hu) with huf | huD
            · rw [hfsucc] at huf
              rcases Finset.mem_insert.mp huf with hud | hufm
              · rw [hud]; exact Finset.mem_insert_self d D
              · exact Finset.mem_insert_of_mem (hfmD hufm)
            · exact Finset.mem_insert_of_mem huD
          have hne_ins : D' ≠ insert d D := by
            intro heq
            exact (complete_imp_locallyMaximal hD).2 d hdD (heq ▸ hD'.1)
          have hcard_lt : D'.card < (insert d D).card := by
            by_contra hge
            exact hne_ins (Finset.eq_of_subset_of_card_le hsub_ins (by omega))
          have hcard_ins := card_insert_eq hdD
          exact ih (m + 1) (by omega) D' hD' (by omega) hsub1
    exact hdesc C₂.card 0 (by omega) C₁ hC₁ hlt (by rw [hf0]; exact Finset.empty_subset C₁)
  have h1 := hno_lt B₁ B₂ hB₁ hB₂
  have h2 := hno_lt B₂ B₁ hB₂ hB₁
  omega

/-- Class comparison: Sum-optimality implies bottleneck-optimality. -/
theorem strongExchange_imp_bottleneckAugmentation {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) (hse : StrongExchange L) :
    BottleneckAugmentation L := by
  have hopt := strongExchange_imp_greedyOptimal hse
  refine ⟨hse.1, ?_⟩
  intro A hA hnc B _ hB
  by_contra hno
  push_neg at hno
  let w : U → ℚ := fun u => if u ∈ A ∪ B then 0 else 1
  have hprefA : GreedyPrefix L w A :=
    accessible_greedyPrefix_of_global_min h0 hacc hA (fun u huA v => by
      have : w u = 0 := by dsimp only [w]; rw [if_pos (Finset.mem_union_left B huA)]
      rw [this]; dsimp only [w]; split_ifs <;> norm_num)
  have hnotloc : ¬ IsLocallyMaximal L A := fun hAloc => hnc (hse.1 A hA hAloc)
  have hex : ∃ z, z ∉ A ∧ insert z A ∈ L := by
    by_contra hall
    push_neg at hall
    exact hnotloc ⟨hA, hall⟩
  obtain ⟨z, hzA, hz_mem⟩ := hex
  have hz_not_AB : z ∉ A ∪ B := by
    intro hzAB
    rcases Finset.mem_union.mp hzAB with hzA' | hzB
    · exact hzA hzA'
    · exact hno z (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩) hz_mem
  have hprefz : GreedyPrefix L w (insert z A) :=
    GreedyPrefix.step hprefA hzA hz_mem (fun y hyA hy_mem => by
      have hy_not_AB : y ∉ A ∪ B := by
        intro hyAB
        rcases Finset.mem_union.mp hyAB with hyA' | hyB
        · exact hyA hyA'
        · exact hno y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩) hy_mem
      dsimp only [w]; rw [if_neg hz_not_AB, if_neg hy_not_AB])
  obtain ⟨G, hGrun, hzG⟩ := greedyPrefix_extend_to_run hprefz
  have hGw := (hopt w G hGrun).2 B hB
  have hBw : totalWeight w B = 0 := by
    rw [totalWeight_indicator_zero_one,
        Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_right]
    simp
  have hGz : (1 : ℚ) ≤ totalWeight w G := by
    have hnonneg : ∀ u, 0 ≤ w u := fun u => by dsimp [w]; split_ifs <;> norm_num
    have h1 := single_le_totalWeight hnonneg (hzG (Finset.mem_insert_self z A))
    dsimp only [w] at h1
    rw [if_neg hz_not_AB] at h1
    exact h1
  linarith

/-- Class collapse for hereditary families: when `L` is hereditary, bottleneck
optimality, sum optimality, and matroid exchange all coincide. -/
theorem hereditary_bottleneckAugmentation_iff_matroidExchange {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hher : IsHereditary L) :
    BottleneckAugmentation L ↔ MatroidExchange L := by
  have hacc := hereditary_imp_accessible hher
  constructor
  · intro hba X hX Y hY hlt
    obtain ⟨B, hBcomp, hYB⟩ := exists_complete_superset hY
    obtain ⟨B₁, hB₁, hXB₁⟩ := exists_complete_superset hX
    have hcard_eq : ∀ C₁ C₂, IsComplete L C₁ → IsComplete L C₂ → C₁.card = C₂.card :=
      fun _ _ h1 h2 => bottleneckAugmentation_equal_card hacc hba h1 h2
    have hbasis_ex : ∀ C₁ C₂, IsComplete L C₁ → IsComplete L C₂ →
        ∀ x ∈ C₁ \ C₂, ∃ y ∈ C₂ \ C₁, insert y (C₁.erase x) ∈ L := by
      intro C₁ C₂ hC₁ hC₂ x hx
      have hx1 : x ∈ C₁ := (Finset.mem_sdiff.mp hx).1
      have hx2 : x ∉ C₂ := (Finset.mem_sdiff.mp hx).2
      have her_mem : C₁.erase x ∈ L := hher C₁ hC₁.1 (C₁.erase x) (Finset.erase_subset x C₁)
      have her_nc : ¬ IsComplete L (C₁.erase x) := by
        intro hc
        have heq := hc.2 C₁ hC₁.1 (Finset.erase_subset x C₁)
        have : x ∈ C₁.erase x := heq ▸ hx1
        exact (Finset.mem_erase.mp this).1 rfl
      obtain ⟨y, hy, hy_mem⟩ := hba.2 (C₁.erase x) her_mem her_nc C₂ hC₂.1 hC₂
      have hy2 : y ∈ C₂ := (Finset.mem_sdiff.mp hy).1
      have hy_not_er : y ∉ C₁.erase x := (Finset.mem_sdiff.mp hy).2
      have hy1 : y ∉ C₁ := fun hy1' =>
        hy_not_er (Finset.mem_erase.mpr ⟨fun hyx => hx2 (hyx ▸ hy2), hy1'⟩)
      exact ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩, hy_mem⟩
    have hswap_ind : ∀ m : ℕ, ∀ C, IsComplete L C → X ⊆ C → (C \ B).card ≤ m →
        ∃ y ∈ Y \ X, insert y X ∈ L := by
      intro m
      induction m with
      | zero =>
        intro C hC hXC hCB0
        have hCB : C ⊆ B := by
          intro u hu
          by_contra huB
          have : 0 < (C \ B).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huB⟩⟩
          omega
        have hCB_eq := Finset.eq_of_subset_of_card_le hCB (by rw [hcard_eq C B hC hBcomp])
        have hYX_ne : (Y \ X).Nonempty := by
          have h1 := card_sdiff_add_card_inter_eq Y X
          have h2 : (Y ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
          exact Finset.card_pos.mp (by omega)
        obtain ⟨y, hy⟩ := hYX_ne
        have hyY := (Finset.mem_sdiff.mp hy).1
        exact ⟨y, hy, hher C hC.1 (insert y X)
          (Finset.insert_subset (hCB_eq.symm ▸ hYB hyY) hXC)⟩
      | succ m ihm =>
        intro C hC hXC hCBm
        by_cases hsubX : C \ B ⊆ X
        · have hCX_sub_B : C \ X ⊆ B := by
            intro u hu
            by_contra huB
            exact (Finset.mem_sdiff.mp hu).2
              (hsubX (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1, huB⟩))
          have hCX_not_sub : ¬ C \ X ⊆ B \ Y := by
            intro hsub_BY
            have h1 := Finset.card_le_card hsub_BY
            have h2 := card_sdiff_add_eq hXC
            have h3 := card_sdiff_add_eq hYB
            have h4 := hcard_eq C B hC hBcomp
            omega
          obtain ⟨y, hyCX, hy_not_BY⟩ := Finset.not_subset.mp hCX_not_sub
          have hyC : y ∈ C := (Finset.mem_sdiff.mp hyCX).1
          have hyX : y ∉ X := (Finset.mem_sdiff.mp hyCX).2
          have hyB : y ∈ B := hCX_sub_B hyCX
          have hyY : y ∈ Y := by
            by_contra hyY'
            exact hy_not_BY (Finset.mem_sdiff.mpr ⟨hyB, hyY'⟩)
          exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyX⟩,
            hher C hC.1 (insert y X) (Finset.insert_subset hyC hXC)⟩
        · obtain ⟨z, hzCB, hzX⟩ := Finset.not_subset.mp hsubX
          obtain ⟨w, hwBC, hswap_mem⟩ := hbasis_ex C B hC hBcomp z hzCB
          have hzC : z ∈ C := (Finset.mem_sdiff.mp hzCB).1
          have hwB : w ∈ B := (Finset.mem_sdiff.mp hwBC).1
          have hwC : w ∉ C := (Finset.mem_sdiff.mp hwBC).2
          let C' := insert w (C.erase z)
          have hC'card : C'.card = C.card := by
            have hw_not_er : w ∉ C.erase z := fun h => hwC (Finset.mem_of_mem_erase h)
            rw [card_insert_eq hw_not_er, Finset.card_erase_add_one hzC]
          have hC'comp : IsComplete L C' := by
            obtain ⟨D, hD, hC'D⟩ := exists_complete_superset hswap_mem
            have hDcard := hcard_eq D C hD hC
            have hle : D.card ≤ C'.card := by rw [hDcard, hC'card]
            have hEq := Finset.eq_of_subset_of_card_le hC'D hle
            rw [← hEq] at hD
            exact hD
          have hXC' : X ⊆ C' := by
            intro u huX
            exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨fun huz => hzX (huz ▸ huX), hXC huX⟩)
          have hC'sdiff : C' \ B = (C \ B).erase z := by
            ext u
            simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨huz, huC⟩, huB⟩
              · exact absurd hwB huB
              · exact ⟨huz, huC, huB⟩
            · rintro ⟨huz, huC, huB⟩
              exact ⟨Or.inr ⟨huz, huC⟩, huB⟩
          have hC'sdiff_card : (C' \ B).card + 1 = (C \ B).card := by
            rw [hC'sdiff]
            exact Finset.card_erase_add_one hzCB
          exact ihm C' hC'comp hXC' (by omega)
    exact hswap_ind (B₁ \ B).card B₁ hB₁ hXB₁ le_rfl
  · intro hmat
    exact strongExchange_imp_bottleneckAugmentation h0 hacc
      (hereditary_matroidExchange_imp_strongExchange hher hmat)

end Target3BottleneckAndComparison

section Target4MinimalObstructions

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- An upward-closed family (goal) `G` of subsets of `U`. -/
def IsUpwardClosed (G : Finset (Finset U)) : Prop :=
  ∀ X ∈ G, ∀ Y : Finset U, X ⊆ Y → Y ∈ G

/-- Minimal members of a goal `G`. -/
def IsMinimalGoal (G : Finset (Finset U)) (S : Finset U) : Prop :=
  S ∈ G ∧ ∀ T ∈ G, T ⊆ S → T = S

/-- Prefixes of greedy removal starting from `Finset.univ`, repeatedly removing
an element of largest weight that keeps the remaining set in `G`. -/
inductive GreedyRemovalPrefix (G : Finset (Finset U)) (w : U → ℚ) : Finset U → Prop
  | univ (hu : Finset.univ ∈ G) : GreedyRemovalPrefix G w Finset.univ
  | step {S : Finset U} {x : U}
      (hS : GreedyRemovalPrefix G w S)
      (hx_mem : x ∈ S)
      (hx_goal : S.erase x ∈ G)
      (hmax : ∀ y ∈ S, S.erase y ∈ G → w y ≤ w x) :
      GreedyRemovalPrefix G w (S.erase x)

/-- Terminal outcome of greedy removal under `w`. -/
def GreedyRemovalRun (G : Finset (Finset U)) (w : U → ℚ) (S : Finset U) : Prop :=
  GreedyRemovalPrefix G w S ∧ ∀ x ∈ S, S.erase x ∉ G

/-- Greedy removal is optimal for `G` under `w`. -/
def GreedyRemovalOptimalFor (G : Finset (Finset U)) (w : U → ℚ) : Prop :=
  ∀ S : Finset U, GreedyRemovalRun G w S →
    IsMinimalGoal G S ∧ ∀ T : Finset U, IsMinimalGoal G T → totalWeight w S ≤ totalWeight w T

/-- Greedy removal is optimal for `G` under every rational weight `w`. -/
def GreedyRemovalOptimal (G : Finset (Finset U)) : Prop :=
  ∀ w : U → ℚ, GreedyRemovalOptimalFor G w

/-- The upward-closed goal generated by a family `O` of obstructions:
sets that hit every obstruction in `O`. -/
def goalOfObstructions (O : Finset (Finset U)) : Finset (Finset U) :=
  Finset.univ.filter (fun S => ∀ C ∈ O, (S ∩ C).Nonempty)

/-- The removable family dual to a goal `G`: sets whose complement lies in `G`. -/
def removableFamily (G : Finset (Finset U)) : Finset (Finset U) :=
  Finset.univ.filter (fun R => (Finset.univ \ R) ∈ G)

/-- The independent sets (obstruction-free sets) associated to obstructions `O`. -/
def indepOfObstructions (O : Finset (Finset U)) : Finset (Finset U) :=
  Finset.univ.filter (fun R => ∀ C ∈ O, ¬ C ⊆ R)

/-- `O` is a family of minimal obstructions: every member is nonempty and `O` is
an antichain under `⊆`. -/
def IsMinimalObstructions (O : Finset (Finset U)) : Prop :=
  (∀ C ∈ O, C.Nonempty) ∧ (∀ C₁ ∈ O, ∀ C₂ ∈ O, C₁ ⊆ C₂ → C₁ = C₂)

/-- The minimal obstructions of an upward-closed goal `G`. -/
def minObstructions (G : Finset (Finset U)) : Finset (Finset U) :=
  Finset.univ.filter (fun C => (Finset.univ \ C) ∉ G ∧ ∀ C' : Finset U, C' ⊂ C → (Finset.univ \ C') ∈ G)

/-- Matroid circuit elimination condition on minimal obstructions `O` (Target 4). -/
def ObstructionElimination (O : Finset (Finset U)) : Prop :=
  ∀ C₁ ∈ O, ∀ C₂ ∈ O, C₁ ≠ C₂ → ∀ e ∈ C₁ ∩ C₂,
    ∃ C₃ ∈ O, C₃ ⊆ (C₁ ∪ C₂).erase e

instance instDecidableIsMinimalObstructions (O : Finset (Finset U)) :
    Decidable (IsMinimalObstructions O) := by
  unfold IsMinimalObstructions; infer_instance

instance instDecidableObstructionElimination (O : Finset (Finset U)) :
    Decidable (ObstructionElimination O) := by
  unfold ObstructionElimination; infer_instance

lemma goalOfObstructions_isUpwardClosed (O : Finset (Finset U)) :
    IsUpwardClosed (goalOfObstructions O) := by
  intro X hX Y hXY
  rw [goalOfObstructions, Finset.mem_filter] at hX ⊢
  refine ⟨Finset.mem_univ Y, fun C hC => ?_⟩
  obtain ⟨u, hu⟩ := hX.2 C hC
  exact ⟨u, Finset.mem_inter.mpr ⟨hXY (Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hu).2⟩⟩

private lemma compl_compl_eq (S : Finset U) : Finset.univ \ (Finset.univ \ S) = S := by
  ext u; simp

private lemma compl_erase_eq_insert_compl (S : Finset U) (x : U) :
    Finset.univ \ (S.erase x) = insert x (Finset.univ \ S) := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase, Finset.mem_insert, true_and,
    not_and, not_not]
  by_cases hux : u = x
  · subst hux; simp
  · simp [hux]

private lemma compl_insert_eq_erase_compl (R : Finset U) (x : U) :
    Finset.univ \ (insert x R) = (Finset.univ \ R).erase x := by
  ext u
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_and,
    not_or]

lemma removableFamily_goalOfObstructions (O : Finset (Finset U)) :
    removableFamily (goalOfObstructions O) = indepOfObstructions O := by
  ext R
  simp only [removableFamily, goalOfObstructions, indepOfObstructions, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h C hC hCR
    obtain ⟨u, hu⟩ := h C hC
    have hu1 := (Finset.mem_inter.mp hu).1
    have hu2 := (Finset.mem_inter.mp hu).2
    exact (Finset.mem_sdiff.mp hu1).2 (hCR hu2)
  · intro h C hC
    have hns : ¬ C ⊆ R := h C hC
    obtain ⟨u, huC, huR⟩ := Finset.not_subset.mp hns
    exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huR⟩, huC⟩⟩

lemma indepOfObstructions_empty_mem {O : Finset (Finset U)} (hO : IsMinimalObstructions O) :
    ∅ ∈ indepOfObstructions O := by
  rw [indepOfObstructions, Finset.mem_filter]
  refine ⟨Finset.mem_univ ∅, fun C hC hsub => ?_⟩
  obtain ⟨u, hu⟩ := hO.1 C hC
  exact absurd (hsub hu) (by simp)

lemma indepOfObstructions_isHereditary (O : Finset (Finset U)) :
    IsHereditary (indepOfObstructions O) := by
  intro X hX Y hYX
  rw [indepOfObstructions, Finset.mem_filter] at hX ⊢
  exact ⟨Finset.mem_univ Y, fun C hC hCY => hX.2 C hC (Finset.Subset.trans hCY hYX)⟩

private lemma totalWeight_add_compl (w : U → ℚ) (S : Finset U) :
    totalWeight w S + totalWeight w (Finset.univ \ S) = totalWeight w Finset.univ := by
  unfold totalWeight
  have hdisj : Disjoint S (Finset.univ \ S) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_sdiff.mp hu2).2 hu1
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
    ext u; by_cases hu : u ∈ S <;> simp [hu]
  rw [← Finset.sum_union hdisj, hunion]

private lemma totalWeight_neg (w : U → ℚ) (R : Finset U) :
    totalWeight (-w) R = - totalWeight w R := by
  unfold totalWeight
  simp [Finset.sum_neg_distrib]

lemma greedyRemovalPrefix_iff_greedyPrefix (G : Finset (Finset U)) (w : U → ℚ) (S : Finset U) :
    GreedyRemovalPrefix G w S ↔ GreedyPrefix (removableFamily G) (-w) (Finset.univ \ S) := by
  constructor
  · intro h
    induction h with
    | univ hu =>
      have h0 : ∅ ∈ removableFamily G := by
        rw [removableFamily, Finset.mem_filter]
        exact ⟨Finset.mem_univ ∅, by simpa using hu⟩
      have he : Finset.univ \ (Finset.univ : Finset U) = ∅ := by ext u; simp
      rw [he]
      exact GreedyPrefix.empty h0
    | @step S x hS hx_mem hx_goal hmax ih =>
      rw [compl_erase_eq_insert_compl]
      apply GreedyPrefix.step ih
      · simp [hx_mem]
      · rw [removableFamily, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rwa [← compl_erase_eq_insert_compl, compl_compl_eq]
      · intro y hy_not hy_mem
        have hyS : y ∈ S := by
          by_contra hyS'
          exact hy_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS'⟩)
        have hy_goal : S.erase y ∈ G := by
          rw [removableFamily, Finset.mem_filter] at hy_mem
          have := hy_mem.2
          rwa [← compl_erase_eq_insert_compl, compl_compl_eq] at this
        have hle := hmax y hyS hy_goal
        simp only [Pi.neg_apply, neg_le_neg_iff]
        exact hle
  · intro h
    have hgen : ∀ R, GreedyPrefix (removableFamily G) (-w) R →
        GreedyRemovalPrefix G w (Finset.univ \ R) := by
      intro R hR
      induction hR with
      | empty h0 =>
        rw [removableFamily, Finset.mem_filter] at h0
        have he : Finset.univ \ (∅ : Finset U) = Finset.univ := by ext u; simp
        rw [he]
        exact GreedyRemovalPrefix.univ (by simpa [he] using h0.2)
      | @step R x hR hx_not hx_mem hmin ih =>
        rw [compl_insert_eq_erase_compl]
        apply GreedyRemovalPrefix.step ih
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not⟩
        · rw [removableFamily, Finset.mem_filter] at hx_mem
          simpa [compl_insert_eq_erase_compl] using hx_mem.2
        · intro y hy_mem_sdiff hy_goal
          have hy_not : y ∉ R := (Finset.mem_sdiff.mp hy_mem_sdiff).2
          have hy_ins : insert y R ∈ removableFamily G := by
            rw [removableFamily, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simpa [compl_insert_eq_erase_compl] using hy_goal⟩
          have hle := hmin y hy_not hy_ins
          simp only [Pi.neg_apply, neg_le_neg_iff] at hle
          exact hle
    have hres := hgen (Finset.univ \ S) h
    rwa [compl_compl_eq] at hres

lemma isMinimalGoal_iff_isComplete (G : Finset (Finset U)) (S : Finset U) :
    IsMinimalGoal G S ↔ IsComplete (removableFamily G) (Finset.univ \ S) := by
  simp only [IsMinimalGoal, IsComplete, removableFamily, Finset.mem_filter, Finset.mem_univ,
    true_and, compl_compl_eq]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun R hR hsub => ?_⟩
    have hTS : Finset.univ \ R ⊆ S := by
      intro u hu
      by_contra huS
      exact (Finset.mem_sdiff.mp hu).2 (hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩))
    have heq := hmin (Finset.univ \ R) hR hTS
    calc
      R = Finset.univ \ (Finset.univ \ R) := (compl_compl_eq R).symm
      _ = Finset.univ \ S := by rw [heq]
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, fun T hT hTS => ?_⟩
    have hsub : Finset.univ \ S ⊆ Finset.univ \ T := by
      intro u hu
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ u, fun huT => (Finset.mem_sdiff.mp hu).2 (hTS huT)⟩
    have heq := hmax (Finset.univ \ T) (by rwa [compl_compl_eq]) hsub
    calc
      T = Finset.univ \ (Finset.univ \ T) := (compl_compl_eq T).symm
      _ = Finset.univ \ (Finset.univ \ S) := by rw [heq]
      _ = S := compl_compl_eq S

lemma greedyRemovalRun_iff_greedyRun (G : Finset (Finset U)) (w : U → ℚ) (S : Finset U) :
    GreedyRemovalRun G w S ↔ GreedyRun (removableFamily G) (-w) (Finset.univ \ S) := by
  unfold GreedyRemovalRun GreedyRun IsLocallyMaximal
  rw [greedyRemovalPrefix_iff_greedyPrefix]
  constructor
  · rintro ⟨hpref, hno⟩
    refine ⟨hpref, greedyPrefix_mem hpref, fun x hx hmem => ?_⟩
    have hxS : x ∈ S := by
      by_contra hxS'
      exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS'⟩)
    rw [removableFamily, Finset.mem_filter] at hmem
    have hgoal : S.erase x ∈ G := by
      have := hmem.2
      rwa [← compl_erase_eq_insert_compl, compl_compl_eq] at this
    exact hno x hxS hgoal
  · rintro ⟨hpref, _, hno⟩
    refine ⟨hpref, fun x hxS hgoal => ?_⟩
    have hx_not : x ∉ Finset.univ \ S := by simp [hxS]
    have hmem : insert x (Finset.univ \ S) ∈ removableFamily G := by
      rw [removableFamily, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rwa [← compl_erase_eq_insert_compl, compl_compl_eq]⟩
    exact hno x hx_not hmem

/-- Exact duality between greedy removal on a goal `G` and greedy addition on its
complement family `removableFamily G`. -/
theorem greedyRemovalOptimal_iff_greedyOptimal (G : Finset (Finset U)) :
    GreedyRemovalOptimal G ↔ GreedyOptimal (removableFamily G) := by
  constructor
  · intro hrem w R hRrun
    have hSrun : GreedyRemovalRun G (-w) (Finset.univ \ R) := by
      rw [greedyRemovalRun_iff_greedyRun, neg_neg, compl_compl_eq]
      exact hRrun
    obtain ⟨hSmin, hSopt⟩ := hrem (-w) (Finset.univ \ R) hSrun
    rw [isMinimalGoal_iff_isComplete, compl_compl_eq] at hSmin
    refine ⟨hSmin, fun B hB => ?_⟩
    have hTmin : IsMinimalGoal G (Finset.univ \ B) := by
      rw [isMinimalGoal_iff_isComplete, compl_compl_eq]
      exact hB
    have hle := hSopt (Finset.univ \ B) hTmin
    have h1 := totalWeight_add_compl w R
    have h2 := totalWeight_add_compl w B
    rw [totalWeight_neg, totalWeight_neg] at hle
    linarith
  · intro hadd w S hSrun
    rw [greedyRemovalRun_iff_greedyRun] at hSrun
    obtain ⟨hRcomp, hRopt⟩ := hadd (-w) (Finset.univ \ S) hSrun
    rw [← isMinimalGoal_iff_isComplete] at hRcomp
    refine ⟨hRcomp, fun T hT => ?_⟩
    have hBcomp : IsComplete (removableFamily G) (Finset.univ \ T) :=
      (isMinimalGoal_iff_isComplete G T).mp hT
    have hle := hRopt (Finset.univ \ T) hBcomp
    have h1 := totalWeight_add_compl w S
    have h2 := totalWeight_add_compl w T
    rw [totalWeight_neg, totalWeight_neg] at hle
    linarith

/-- Whitney cryptomorphism: for minimal obstructions `O`, the obstruction-free
family satisfies matroid exchange if and only if `O` satisfies circuit elimination. -/
theorem matroidExchange_indepOfObstructions_iff_obstructionElimination
    {O : Finset (Finset U)} (hO : IsMinimalObstructions O) :
    MatroidExchange (indepOfObstructions O) ↔ ObstructionElimination O := by
  let L := indepOfObstructions O
  have hher : IsHereditary L := indepOfObstructions_isHereditary O
  constructor
  · intro hmat C₁ hC₁ C₂ hC₂ hne e he
    by_contra hno
    push_neg at hno
    let Z := (C₁ ∪ C₂).erase e
    have hZ_mem : Z ∈ L := by
      dsimp only [L]
      rw [indepOfObstructions, Finset.mem_filter]
      exact ⟨Finset.mem_univ Z, hno⟩
    have hI0_sub : C₁ ∩ C₂ ⊂ C₁ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
      have h12 : C₁ ⊆ C₂ := by
        intro u hu
        rw [← heq] at hu
        exact (Finset.mem_inter.mp hu).2
      exact hO.2 C₁ hC₁ C₂ hC₂ h12
    have hI0_mem : C₁ ∩ C₂ ∈ L := by
      dsimp only [L]
      rw [indepOfObstructions, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun C hC hsub => ?_⟩
      have hC_sub_C₁ : C ⊆ C₁ := Finset.Subset.trans hsub Finset.inter_subset_left
      have hCC₁ : C = C₁ := hO.2 C hC C₁ hC₁ hC_sub_C₁
      rw [hCC₁] at hsub
      exact hI0_sub.2 (Finset.Subset.antisymm (Finset.inter_subset_left : C₁ ∩ C₂ ⊆ C₁) hsub)
    have hext : ∀ k : ℕ, ∀ I ∈ L, C₁ ∩ C₂ ⊆ I → I ⊆ C₁ ∪ C₂ →
        (C₁ ∪ C₂).card - I.card ≤ k →
        ∃ M ∈ L, C₁ ∩ C₂ ⊆ M ∧ M ⊆ C₁ ∪ C₂ ∧
          ∀ u ∈ (C₁ ∪ C₂) \ M, insert u M ∉ L := by
      intro k
      induction k with
      | zero =>
        intro I hI h1 h2 hle
        refine ⟨I, hI, h1, h2, fun u hu _ => ?_⟩
        have hEq := Finset.eq_of_subset_of_card_le h2 (by omega)
        exact (Finset.mem_sdiff.mp hu).2 (hEq.symm ▸ (Finset.mem_sdiff.mp hu).1)
      | succ k ih =>
        intro I hI h1 h2 hle
        by_cases hmax : ∀ u ∈ (C₁ ∪ C₂) \ I, insert u I ∉ L
        · exact ⟨I, hI, h1, h2, hmax⟩
        · push_neg at hmax
          obtain ⟨u, hu, hu_mem⟩ := hmax
          have huU : u ∈ C₁ ∪ C₂ := (Finset.mem_sdiff.mp hu).1
          have huI : u ∉ I := (Finset.mem_sdiff.mp hu).2
          have hcard' := card_insert_eq huI
          have hleU := Finset.card_le_card (Finset.insert_subset huU h2)
          exact ih (insert u I) hu_mem (Finset.Subset.trans h1 (Finset.subset_insert u I))
            (Finset.insert_subset huU h2) (by omega)
    obtain ⟨M, hM, hIM, hMU, hMmax⟩ :=
      hext ((C₁ ∪ C₂).card - (C₁ ∩ C₂).card) (C₁ ∩ C₂) hI0_mem (Finset.Subset.refl _)
        (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left) le_rfl
    have hZcard : Z.card + 1 = (C₁ ∪ C₂).card :=
      Finset.card_erase_add_one (Finset.mem_union_left C₂ (Finset.mem_inter.mp he).1)
    have hMZ_ge : Z.card ≤ M.card := by
      by_contra hlt
      obtain ⟨u, hu, hu_mem⟩ := hmat M hM Z hZ_mem (by omega)
      have huZ : u ∈ Z := (Finset.mem_sdiff.mp hu).1
      have huM : u ∉ M := (Finset.mem_sdiff.mp hu).2
      exact hMmax u (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase huZ, huM⟩) hu_mem
    have hM_ne_U : M ≠ C₁ ∪ C₂ := by
      intro heq
      dsimp only [L] at hM
      rw [indepOfObstructions, Finset.mem_filter] at hM
      exact hM.2 C₁ hC₁ (heq.symm ▸ Finset.subset_union_left)
    have hMcard_lt : M.card < (C₁ ∪ C₂).card := by
      by_contra hge
      exact hM_ne_U (Finset.eq_of_subset_of_card_le hMU (by omega))
    have hsdiff_card : ((C₁ ∪ C₂) \ M).card = 1 := by
      have := card_sdiff_add_eq hMU
      omega
    obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < ((C₁ ∪ C₂) \ M).card)
    have hhU : h ∈ C₁ ∪ C₂ := (Finset.mem_sdiff.mp hh).1
    have hhM : h ∉ M := (Finset.mem_sdiff.mp hh).2
    have hMeq : M = (C₁ ∪ C₂).erase h := by
      have hsub : M ⊆ (C₁ ∪ C₂).erase h := fun u hu =>
        Finset.mem_erase.mpr ⟨fun huh => hhM (huh ▸ hu), hMU hu⟩
      have hcard_er := Finset.card_erase_add_one hhU
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hh_not_inter : h ∉ C₁ ∩ C₂ := fun hhi => hhM (hIM hhi)
    dsimp only [L] at hM
    rw [indepOfObstructions, Finset.mem_filter] at hM
    by_cases hh1 : h ∈ C₁
    · have hh2 : h ∉ C₂ := fun hh2' => hh_not_inter (Finset.mem_inter.mpr ⟨hh1, hh2'⟩)
      have hC₂M : C₂ ⊆ M := by
        rw [hMeq]
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun huh => hh2 (huh ▸ hu), Finset.mem_union_right C₁ hu⟩
      exact hM.2 C₂ hC₂ hC₂M
    · have hC₁M : C₁ ⊆ M := by
        rw [hMeq]
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun huh => hh1 (huh ▸ hu), Finset.mem_union_left C₂ hu⟩
      exact hM.2 C₁ hC₁ hC₁M
  · intro helim X hX Y hY hlt
    have haux : ∀ k : ℕ, ∀ I ∈ L, I ⊆ X ∪ Y → X.card < I.card → (X \ I).card ≤ k →
        ∃ y ∈ Y \ X, insert y X ∈ L := by
      intro k
      induction k with
      | zero =>
        intro I hI hIU hIlt hXI0
        have hXI : X ⊆ I := by
          intro u hu
          by_contra huI
          have : 0 < (X \ I).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huI⟩⟩
          omega
        have hIX_ne : (I \ X).Nonempty := by
          have := card_sdiff_add_eq hXI
          exact Finset.card_pos.mp (by omega)
        obtain ⟨y, hy⟩ := hIX_ne
        have hyI : y ∈ I := (Finset.mem_sdiff.mp hy).1
        have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
        have hyY : y ∈ Y := by
          rcases Finset.mem_union.mp (hIU hyI) with hyX' | hyY'
          · exact absurd hyX' hyX
          · exact hyY'
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyX⟩,
          hher I hI (insert y X) (Finset.insert_subset hyI hXI)⟩
      | succ k ih =>
        intro I hI hIU hIlt hXIk
        by_cases hXI : X ⊆ I
        · have hzero : (X \ I).card = 0 := by
            rw [Finset.sdiff_eq_empty_iff_subset.mpr hXI, Finset.card_empty]
          exact ih I hI hIU hIlt (by omega)
        · obtain ⟨x, hxX, hxI⟩ := Finset.not_subset.mp hXI
          by_cases hx_ins : insert x I ∈ L
          · have hcard' := card_insert_eq hxI
            have hsdiff : X \ insert x I = (X \ I).erase x := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
            have hsdiff_card : (X \ insert x I).card + 1 = (X \ I).card := by
              rw [hsdiff]
              exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hxX, hxI⟩)
            exact ih (insert x I) hx_ins
              (Finset.insert_subset (Finset.mem_union_left Y hxX) hIU) (by omega) (by omega)
          · have hC₁_ex : ∃ C₁ ∈ O, C₁ ⊆ insert x I := by
              by_contra hall
              push_neg at hall
              exact hx_ins (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
            obtain ⟨C₁, hC₁, hC₁sub⟩ := hC₁_ex
            have hxC₁ : x ∈ C₁ := by
              by_contra hxC₁'
              have hsubI : C₁ ⊆ I := fun u hu => by
                rcases Finset.mem_insert.mp (hC₁sub hu) with rfl | huI
                · exact absurd hu hxC₁'
                · exact huI
              exact (Finset.mem_filter.mp hI).2 C₁ hC₁ hsubI
            have hC₁_not_X : ¬ C₁ ⊆ X := fun hsubX => (Finset.mem_filter.mp hX).2 C₁ hC₁ hsubX
            obtain ⟨y, hyC₁, hyX⟩ := Finset.not_subset.mp hC₁_not_X
            have hyI : y ∈ I := by
              rcases Finset.mem_insert.mp (hC₁sub hyC₁) with rfl | hyI'
              · exact absurd hxX hyX
              · exact hyI'
            let I' := insert x (I.erase y)
            by_cases hI'mem : I' ∈ L
            · have hx_not_er : x ∉ I.erase y := fun h => hxI (Finset.mem_of_mem_erase h)
              have hI'card : I'.card = I.card := by
                rw [card_insert_eq hx_not_er, Finset.card_erase_add_one hyI]
              have hI'U : I' ⊆ X ∪ Y :=
                Finset.insert_subset (Finset.mem_union_left Y hxX)
                  (Finset.Subset.trans (Finset.erase_subset y I) hIU)
              have hI'sdiff : X \ I' = (X \ I).erase x := by
                ext u
                simp only [I', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
                constructor
                · rintro ⟨huX, hux, hner⟩
                  refine ⟨hux, huX, fun huI => hner ⟨fun huy => hyX (huy ▸ huX), huI⟩⟩
                · rintro ⟨hux, huX, huI⟩
                  exact ⟨huX, hux, fun h => huI h.2⟩
              have hI'sdiff_card : (X \ I').card + 1 = (X \ I).card := by
                rw [hI'sdiff]
                exact Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hxX, hxI⟩)
              exact ih I' hI'mem hI'U (by omega) (by omega)
            · have hC₂_ex : ∃ C₂ ∈ O, C₂ ⊆ I' := by
                by_contra hall
                push_neg at hall
                exact hI'mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
              obtain ⟨C₂, hC₂, hC₂sub⟩ := hC₂_ex
              have hxC₂ : x ∈ C₂ := by
                by_contra hxC₂'
                have hsubI : C₂ ⊆ I := fun u hu => by
                  rcases Finset.mem_insert.mp (hC₂sub hu) with rfl | huI
                  · exact absurd hu hxC₂'
                  · exact Finset.mem_of_mem_erase huI
                exact (Finset.mem_filter.mp hI).2 C₂ hC₂ hsubI
              have hne : C₁ ≠ C₂ := by
                intro heq
                have hyC₂ : y ∈ C₂ := heq ▸ hyC₁
                rcases Finset.mem_insert.mp (hC₂sub hyC₂) with hyx | hyer
                · exact hyX (hyx ▸ hxX)
                · exact (Finset.mem_erase.mp hyer).1 rfl
              obtain ⟨C₃, hC₃, hC₃sub⟩ :=
                helim C₁ hC₁ C₂ hC₂ hne x (Finset.mem_inter.mpr ⟨hxC₁, hxC₂⟩)
              have hC₃I : C₃ ⊆ I := by
                intro u hu
                have hu' := hC₃sub hu
                have hux : u ≠ x := (Finset.mem_erase.mp hu').1
                rcases Finset.mem_union.mp (Finset.mem_erase.mp hu').2 with hu1 | hu2
                · rcases Finset.mem_insert.mp (hC₁sub hu1) with rfl | huI
                  · exact absurd rfl hux
                  · exact huI
                · rcases Finset.mem_insert.mp (hC₂sub hu2) with rfl | huI
                  · exact absurd rfl hux
                  · exact Finset.mem_of_mem_erase huI
              exact absurd hC₃I ((Finset.mem_filter.mp hI).2 C₃ hC₃)
    exact haux (X \ Y).card Y hY Finset.subset_union_right hlt le_rfl

/-- Target 4: For an upward-closed goal specified by minimal obstructions `O`,
greedy removal is optimal for every weight if and only if `O` satisfies circuit
elimination. -/
theorem greedyRemovalOptimal_iff_obstructionElimination
    {O : Finset (Finset U)} (hO : IsMinimalObstructions O) :
    GreedyRemovalOptimal (goalOfObstructions O) ↔ ObstructionElimination O := by
  rw [greedyRemovalOptimal_iff_greedyOptimal, removableFamily_goalOfObstructions,
      hereditary_greedyOptimal_iff_matroidExchange
        (indepOfObstructions_empty_mem hO) (indepOfObstructions_isHereditary O),
      matroidExchange_indepOfObstructions_iff_obstructionElimination hO]

lemma minObstructions_isMinimal {G : Finset (Finset U)} (hu : Finset.univ ∈ G) :
    IsMinimalObstructions (minObstructions G) := by
  constructor
  · intro C hC
    rw [minObstructions, Finset.mem_filter] at hC
    rcases Finset.eq_empty_or_nonempty C with rfl | hne
    · exfalso
      have he : Finset.univ \ (∅ : Finset U) = Finset.univ := by ext u; simp
      exact hC.2.1 (by simpa [he] using hu)
    · exact hne
  · intro C₁ hC₁ C₂ hC₂ hsub
    rw [minObstructions, Finset.mem_filter] at hC₁ hC₂
    by_contra hne
    have hss : C₁ ⊂ C₂ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact hC₁.2.1 (hC₂.2.2 C₁ hss)

lemma goalOfObstructions_minObstructions {G : Finset (Finset U)}
    (hup : IsUpwardClosed G) :
    goalOfObstructions (minObstructions G) = G := by
  ext S
  rw [goalOfObstructions, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hS_not
    have hmin : ∀ k : ℕ, ∀ R : Finset U, R.card ≤ k → (Finset.univ \ R) ∉ G →
        ∃ C ⊆ R, C ∈ minObstructions G := by
      intro k
      induction k with
      | zero =>
        intro R hR0 hRnot
        refine ⟨R, Finset.Subset.refl R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, hRnot, ?_⟩⟩
        intro C' hC'
        have hlt := Finset.card_lt_card hC'
        omega
      | succ k ih =>
        intro R hRk hRnot
        by_cases hall : ∀ C' : Finset U, C' ⊂ R → (Finset.univ \ C') ∈ G
        · exact ⟨R, Finset.Subset.refl R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, hRnot, hall⟩⟩
        · push_neg at hall
          obtain ⟨C', hC'ss, hC'not⟩ := hall
          have hlt := Finset.card_lt_card hC'ss
          obtain ⟨C, hCC', hCmem⟩ := ih C' (by omega) hC'not
          exact ⟨C, Finset.Subset.trans hCC' hC'ss.1, hCmem⟩
    obtain ⟨C, hCsub, hCmem⟩ := hmin (Finset.univ \ S).card (Finset.univ \ S) le_rfl
      (by rwa [compl_compl_eq])
    obtain ⟨u, hu⟩ := h C hCmem
    have huS := (Finset.mem_inter.mp hu).1
    have huC := (Finset.mem_inter.mp hu).2
    exact (Finset.mem_sdiff.mp (hCsub huC)).2 huS
  · intro hS C hC
    rw [minObstructions, Finset.mem_filter] at hC
    by_contra hempty
    have hsub : S ⊆ Finset.univ \ C := by
      intro u huS
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huC => ?_⟩
      exact hempty ⟨u, Finset.mem_inter.mpr ⟨huS, huC⟩⟩
    exact hC.2.1 (hup S hS (Finset.univ \ C) hsub)

/-- Corollary for any nonempty upward-closed goal `G`: greedy removal is optimal
for every weight if and only if its minimal obstructions satisfy circuit elimination. -/
theorem greedyRemovalOptimal_upwardClosed_iff {G : Finset (Finset U)}
    (hup : IsUpwardClosed G) (hu : Finset.univ ∈ G) :
    GreedyRemovalOptimal G ↔ ObstructionElimination (minObstructions G) := by
  have hG := goalOfObstructions_minObstructions hup
  conv_lhs => rw [← hG]
  exact greedyRemovalOptimal_iff_obstructionElimination (minObstructions_isMinimal hu)

end Target4MinimalObstructions

section GeneralizationApproximationBound

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Rank of a family `L`: maximum cardinality of its members. -/
def familyRank (L : Finset (Finset U)) : ℕ :=
  L.sup Finset.card

/-- Layerwise Strong Exchange at cardinality `k`. -/
def LayerSE (L : Finset (Finset U)) (k : ℕ) : Prop :=
  ∀ A ∈ L, A.card = k → ∀ B ∈ L, IsComplete L B → A ⊆ B →
    ∀ x : U, x ∉ B → insert x A ∈ L →
      ∃ y ∈ B \ A, insert y A ∈ L ∧ insert x (B.erase y) ∈ L

instance instDecidableLayerSE (L : Finset (Finset U)) (k : ℕ) : Decidable (LayerSE L k) := by
  unfold LayerSE IsComplete
  infer_instance

/-- Number of layers `< m` where Strong Exchange fails. -/
def badLayersBelow (L : Finset (Finset U)) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k => ¬ LayerSE L k)).card

/-- Exchange deficiency of `L`: number of layers below `familyRank L` violating
Strong Exchange. Equals `0` if and only if `StrongExchange L` holds (under
`BottleneckAugmentation L`). -/
def exchangeDeficiency (L : Finset (Finset U)) : ℕ :=
  badLayersBelow L (familyRank L)

/-- Combinatorial approximation factor `1 + exchangeDeficiency L` depending solely
on `L`. -/
def approxFactor (L : Finset (Finset U)) : ℚ :=
  1 + (exchangeDeficiency L : ℚ)

lemma badLayersBelow_zero (L : Finset (Finset U)) : badLayersBelow L 0 = 0 := by
  simp [badLayersBelow]

lemma badLayersBelow_succ (L : Finset (Finset U)) (k : ℕ) :
    badLayersBelow L (k + 1) = badLayersBelow L k + (if LayerSE L k then 0 else 1) := by
  unfold badLayersBelow
  rw [Finset.range_add_one, Finset.filter_insert]
  have hk_not : k ∉ (Finset.range k).filter (fun j => ¬ LayerSE L j) := by simp
  by_cases h : LayerSE L k
  · simp [h]
  · simp [h, card_insert_eq hk_not]

lemma badLayersBelow_mono (L : Finset (Finset U)) {m n : ℕ} (h : m ≤ n) :
    badLayersBelow L m ≤ badLayersBelow L n := by
  unfold badLayersBelow
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

lemma complete_card_eq_familyRank {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L)
    {B : Finset U} (hB : IsComplete L B) :
    B.card = familyRank L := by
  apply le_antisymm
  · exact Finset.le_sup (f := Finset.card) hB.1
  · unfold familyRank
    rw [Finset.sup_le_iff]
    intro X hX
    obtain ⟨C, hC, hXC⟩ := exists_complete_superset hX
    have hCB := bottleneckAugmentation_equal_card hacc hba hC hB
    exact le_trans (Finset.card_le_card hXC) (by omega)

lemma exchangeDeficiency_eq_zero_iff_strongExchange {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L) :
    exchangeDeficiency L = 0 ↔ StrongExchange L := by
  constructor
  · intro hzero
    refine ⟨hba.1, fun B₁ _ B₂ _ hB₁ hB₂ => bottleneckAugmentation_equal_card hacc hba hB₁ hB₂, ?_⟩
    intro A hA B hBmem hB hAB x hxB hxA_mem
    have hBrank := complete_card_eq_familyRank hacc hba hB
    have hAlt : A.card < familyRank L := by
      have hle : A.card ≤ B.card := Finset.card_le_card hAB
      have hne : A ≠ B := by
        intro heq
        subst heq
        exact (complete_imp_locallyMaximal hB).2 x hxB hxA_mem
      have hlt : A.card < B.card := by
        by_contra hge
        exact hne (Finset.eq_of_subset_of_card_le hAB (by omega))
      omega
    have hlayer : LayerSE L A.card := by
      by_contra hnot
      have hmem : A.card ∈ (Finset.range (familyRank L)).filter (fun k => ¬ LayerSE L k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hAlt, hnot⟩
      have hpos : 0 < exchangeDeficiency L := Finset.card_pos.mpr ⟨A.card, hmem⟩
      omega
    exact hlayer A hA rfl B hBmem hB hAB x hxB hxA_mem
  · intro hse
    unfold exchangeDeficiency badLayersBelow
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    push_neg
    intro A hA _ B hBmem hB hAB x hxB hxA_mem
    exact hse.2.2 A hA B hBmem hB hAB x hxB hxA_mem

lemma approxFactor_eq_one_iff_strongExchange {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L) :
    approxFactor L = 1 ↔ StrongExchange L := by
  unfold approxFactor
  rw [← exchangeDeficiency_eq_zero_iff_strongExchange hacc hba]
  constructor
  · intro h
    have hq : (exchangeDeficiency L : ℚ) = 0 := by linarith
    exact_mod_cast hq
  · intro h
    simp [h]

lemma layerSE_top {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L) (hr : 1 ≤ familyRank L) :
    LayerSE L (familyRank L - 1) := by
  intro A _ hAcard B _ hB hAB x _ hxA_mem
  have hBrank := complete_card_eq_familyRank hacc hba hB
  have hdiff : (B \ A).card = 1 := by
    have := card_sdiff_add_eq hAB
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (B \ A).card)
  have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
  have hyA : y ∉ A := (Finset.mem_sdiff.mp hy).2
  have hins : insert y A = B := by
    have hsub := Finset.insert_subset hyB hAB
    have hcard := card_insert_eq hyA
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have her : B.erase y = A := by
    rw [← hins, Finset.erase_insert hyA]
  exact ⟨y, hy, hins.symm ▸ hB.1, her.symm ▸ hxA_mem⟩

lemma approxFactor_le_rank {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L) (hr : 1 ≤ familyRank L) :
    approxFactor L ≤ (familyRank L : ℚ) := by
  unfold approxFactor exchangeDeficiency
  have hsplit : familyRank L = (familyRank L - 1) + 1 := by omega
  have hbad : badLayersBelow L (familyRank L) = badLayersBelow L (familyRank L - 1) := by
    conv_lhs => rw [hsplit]
    rw [badLayersBelow_succ, if_pos (layerSE_top hacc hba hr), add_zero]
  have hle : badLayersBelow L (familyRank L - 1) ≤ familyRank L - 1 := by
    unfold badLayersBelow
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hle' : badLayersBelow L (familyRank L) + 1 ≤ familyRank L := by omega
  have hq : (badLayersBelow L (familyRank L) : ℚ) + 1 ≤ (familyRank L : ℚ) := by
    exact_mod_cast hle'
  linarith

/-- Generalization (Positive Bound): On any bottleneck-optimal accessible family,
every greedy run under any nonnegative weight achieves total weight at most
`approxFactor L` times the optimum, with `approxFactor L = 1` iff `StrongExchange L`. -/
theorem greedy_approx_ratio_bound {L : Finset (Finset U)}
    (hacc : IsAccessible L) (hba : BottleneckAugmentation L)
    {w : U → ℚ} (hw : ∀ u, 0 ≤ w u)
    {G B : Finset U} (hG : GreedyRun L w G) (hB : IsComplete L B) :
    totalWeight w G ≤ approxFactor L * totalWeight w B := by
  have hBw_nonneg : 0 ≤ totalWeight w B := Finset.sum_nonneg (fun u _ => hw u)
  have hinv : ∀ {X : Finset U}, GreedyPrefix L w X →
      ∃ B', IsComplete L B' ∧ X ⊆ B' ∧
        totalWeight w B' ≤ (1 + (badLayersBelow L X.card : ℚ)) * totalWeight w B := by
    intro X hX
    induction hX with
    | empty _ =>
      refine ⟨B, hB, Finset.empty_subset B, ?_⟩
      simp [badLayersBelow_zero]
    | @step X x hX hx_not hx_mem hmin ih =>
      obtain ⟨B', hB'comp, hXB', hB'w⟩ := ih
      have hcard_ins := card_insert_eq hx_not
      by_cases hxB' : x ∈ B'
      · refine ⟨B', hB'comp, Finset.insert_subset hxB' hXB', ?_⟩
        have hmono : badLayersBelow L X.card ≤ badLayersBelow L (insert x X).card :=
          badLayersBelow_mono L (by omega)
        have hmono_q : (badLayersBelow L X.card : ℚ) ≤ (badLayersBelow L (insert x X).card : ℚ) := by
          exact_mod_cast hmono
        nlinarith
      · by_cases hlayer : LayerSE L X.card
        · obtain ⟨y, hy_sdiff, hy_ins, hswap_mem⟩ :=
            hlayer X (greedyPrefix_mem hX) rfl B' hB'comp.1 hB'comp hXB' x hxB' hx_mem
          have hyB' : y ∈ B' := (Finset.mem_sdiff.mp hy_sdiff).1
          have hyX : y ∉ X := (Finset.mem_sdiff.mp hy_sdiff).2
          let B'' := insert x (B'.erase y)
          have hx_not_er : x ∉ B'.erase y := fun h => hxB' (Finset.mem_of_mem_erase h)
          have hB''card : B''.card = B'.card := by
            rw [card_insert_eq hx_not_er, Finset.card_erase_add_one hyB']
          have hB''comp : IsComplete L B'' := by
            obtain ⟨C, hCcomp, hB''C⟩ := exists_complete_superset hswap_mem
            have hcard_eq := bottleneckAugmentation_equal_card hacc hba hCcomp hB'comp
            have hle : C.card ≤ B''.card := by rw [hcard_eq, hB''card]
            have hCeq := Finset.eq_of_subset_of_card_le hB''C hle
            rw [← hCeq] at hCcomp
            exact hCcomp
          have hsub : insert x X ⊆ B'' := by
            intro u hu
            rcases Finset.mem_insert.mp hu with hux | huX
            · rw [hux]
              exact Finset.mem_insert_self x _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨fun huy => hyX (huy ▸ huX), hXB' huX⟩)
          have hwxy : w x ≤ w y := hmin y hyX hy_ins
          have hwB'' : totalWeight w B'' ≤ totalWeight w B' := by
            unfold totalWeight
            change ∑ u ∈ insert x (B'.erase y), w u ≤ ∑ u ∈ B', w u
            rw [Finset.sum_insert hx_not_er, sum_eq_add_sum_erase w hyB']
            linarith
          have hbad_eq : badLayersBelow L (insert x X).card = badLayersBelow L X.card := by
            rw [hcard_ins, badLayersBelow_succ, if_pos hlayer, add_zero]
          refine ⟨B'', hB''comp, hsub, ?_⟩
          rw [hbad_eq]
          exact le_trans hwB'' hB'w
        · obtain ⟨B'', hB''comp, hsub1, hsub2⟩ :=
            extend_inside_bottleneck hba hx_mem hB'comp
          have hB''sub : B'' ⊆ insert x B' := by
            intro u hu
            rcases Finset.mem_union.mp (hsub2 hu) with hu1 | hu2
            · rcases Finset.mem_insert.mp hu1 with hux | huX
              · rw [hux]
                exact Finset.mem_insert_self x B'
              · exact Finset.mem_insert_of_mem (hXB' huX)
            · exact Finset.mem_insert_of_mem hu2
          have hw_le1 : totalWeight w B'' ≤ w x + totalWeight w B' := by
            have h1 := totalWeight_mono hw hB''sub
            unfold totalWeight at h1 ⊢
            rw [Finset.sum_insert hxB'] at h1
            exact h1
          have hXnc : ¬ IsComplete L X := by
            intro hXc
            have heq := hXc.2 (insert x X) hx_mem (Finset.subset_insert x X)
            exact hx_not (heq ▸ Finset.mem_insert_self x X)
          obtain ⟨y, hy_sdiff, hy_mem⟩ := hba.2 X (greedyPrefix_mem hX) hXnc B hB.1 hB
          have hwx_le_B : w x ≤ totalWeight w B :=
            le_trans (hmin y (Finset.mem_sdiff.mp hy_sdiff).2 hy_mem)
              (single_le_totalWeight hw (Finset.mem_sdiff.mp hy_sdiff).1)
          have hbad_succ : badLayersBelow L (insert x X).card = badLayersBelow L X.card + 1 := by
            rw [hcard_ins, badLayersBelow_succ, if_neg hlayer]
          refine ⟨B'', hB''comp, hsub1, ?_⟩
          rw [hbad_succ]
          push_cast
          linarith
  obtain ⟨B', hB'comp, hGB', hB'w⟩ := hinv hG.1
  have hGcomp := hba.1 G (greedyPrefix_mem hG.1) hG.2
  have hGeq : B' = G := hGcomp.2 B' hB'comp.1 hGB'
  have hGrank := complete_card_eq_familyRank hacc hba hGcomp
  rw [← hGeq]
  unfold approxFactor exchangeDeficiency
  rwa [← hGrank]

/-- Generalization (Sharp Dichotomy): Whenever `BottleneckAugmentation` fails on an
accessible family whose locally maximal states are complete, NO finite approximation
ratio bound exists, even for strictly positive weights. -/
theorem not_bottleneckAugmentation_unbounded_ratio {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L)
    (hloc : ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X)
    (hnba : ¬ BottleneckAugmentation L) :
    ∀ C : ℚ, ∃ (w : U → ℚ) (G B : Finset U),
      (∀ u, 0 < w u) ∧ GreedyRun L w G ∧ IsComplete L B ∧
      C * totalWeight w B < totalWeight w G := by
  have hex_fail : ∃ A ∈ L, ¬ IsComplete L A ∧ ∃ B ∈ L, IsComplete L B ∧
      ∀ x ∈ B \ A, insert x A ∉ L := by
    by_contra hall
    push_neg at hall
    apply hnba
    exact ⟨hloc, fun A hA hnc B hBmem hB => by
      by_contra hno
      push_neg at hno
      obtain ⟨x, hx, hxmem⟩ := hall A hA hnc B hBmem hB
      exact hno x hx hxmem⟩
  obtain ⟨A, hA, hnc, B, _, hB, hno⟩ := hex_fail
  intro C
  let M : ℚ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hMC : C ≤ M := le_max_left C 1
  let D : ℚ := M * ((B.card : ℚ) + 1) + 1
  have hBcard_nonneg : (0 : ℚ) ≤ (B.card : ℚ) := Nat.cast_nonneg B.card
  have hD_gt_one : 1 < D := by
    dsimp [D]
    nlinarith
  have hD_pos : 0 < D := by linarith
  let ε : ℚ := 1 / D
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one hD_pos]
    exact hD_gt_one
  let w : U → ℚ := fun u => if u ∈ A ∪ B then ε else 1
  have hw_pos : ∀ u, 0 < w u := fun u => by
    dsimp [w]; split_ifs
    · exact hε_pos
    · norm_num
  have hprefA : GreedyPrefix L w A :=
    accessible_greedyPrefix_of_global_min h0 hacc hA (fun u huA v => by
      have : w u = ε := by dsimp only [w]; rw [if_pos (Finset.mem_union_left B huA)]
      rw [this]; dsimp only [w]; split_ifs <;> linarith)
  have hnotloc : ¬ IsLocallyMaximal L A := fun hAloc => hnc (hloc A hA hAloc)
  have hex : ∃ z, z ∉ A ∧ insert z A ∈ L := by
    by_contra hall
    push_neg at hall
    exact hnotloc ⟨hA, hall⟩
  obtain ⟨z, hzA, hz_mem⟩ := hex
  have hz_not_AB : z ∉ A ∪ B := by
    intro hzAB
    rcases Finset.mem_union.mp hzAB with hzA' | hzB
    · exact hzA hzA'
    · exact hno z (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩) hz_mem
  have hprefz : GreedyPrefix L w (insert z A) :=
    GreedyPrefix.step hprefA hzA hz_mem (fun y hyA hy_mem => by
      have hy_not_AB : y ∉ A ∪ B := by
        intro hyAB
        rcases Finset.mem_union.mp hyAB with hyA' | hyB
        · exact hyA hyA'
        · exact hno y (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩) hy_mem
      dsimp only [w]; rw [if_neg hz_not_AB, if_neg hy_not_AB])
  obtain ⟨G, hGrun, hzG⟩ := greedyPrefix_extend_to_run hprefz
  refine ⟨w, G, B, hw_pos, hGrun, hB, ?_⟩
  have hGw_ge : (1 : ℚ) ≤ totalWeight w G := by
    have h1 := single_le_totalWeight (fun u => le_of_lt (hw_pos u))
      (hzG (Finset.mem_insert_self z A))
    dsimp only [w] at h1
    rw [if_neg hz_not_AB] at h1
    exact h1
  have hBw_eq : totalWeight w B = (B.card : ℚ) * ε := by
    unfold totalWeight
    calc
      ∑ u ∈ B, w u = ∑ _u ∈ B, ε := by
        apply Finset.sum_congr rfl
        intro u hu
        dsimp only [w]; rw [if_pos (Finset.mem_union_right A hu)]
      _ = (B.card : ℚ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hCB_lt : C * totalWeight w B < 1 := by
    rw [hBw_eq]
    have h1 : C * ((B.card : ℚ) * ε) ≤ M * ((B.card : ℚ) * ε) := by
      have : 0 ≤ (B.card : ℚ) * ε := mul_nonneg hBcard_nonneg (le_of_lt hε_pos)
      exact mul_le_mul_of_nonneg_right hMC this
    have h2 : M * ((B.card : ℚ) * ε) < 1 := by
      dsimp [ε]
      rw [← mul_assoc, mul_one_div, div_lt_one hD_pos]
      dsimp [D]
      nlinarith
    linarith
  linarith

end GeneralizationApproximationBound

section ComputableDecisionProcedure

variable {U : Type*} [DecidableEq U]

/-- Total computable first-match combinator on lists. -/
def firstSome {α β : Type*} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as =>
    match f a with
    | some b => some b
    | none => firstSome f as

lemma firstSome_eq_none_iff {α β : Type*} (f : α → Option β) :
    ∀ l : List α, firstSome f l = none ↔ ∀ a ∈ l, f a = none
  | [] => by simp [firstSome]
  | a :: as => by
    simp only [firstSome, List.mem_cons, forall_eq_or_imp]
    cases h : f a with
    | none => simpa using firstSome_eq_none_iff f as
    | some b => simp

lemma firstSome_eq_some {α β : Type*} (f : α → Option β) :
    ∀ {l : List α} {b : β}, firstSome f l = some b → ∃ a ∈ l, f a = some b
  | [], _, h => by simp [firstSome] at h
  | a :: as, b, h => by
    simp only [firstSome] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := firstSome_eq_some f h
      exact ⟨x, by simp [hx], hfx⟩
    | some b' =>
      rw [hfa] at h
      cases h
      exact ⟨a, by simp, hfa⟩

/-- Computable test for local maximality against an element list `elems`. -/
def isLocallyMaxBool (elems : List U) (L : Finset (Finset U)) (X : Finset U) : Bool :=
  decide (X ∈ L) && elems.all (fun x => decide (x ∈ X) || decide (insert x X ∉ L))

/-- Computable test for completeness against a listed family `Llist`. -/
def isCompleteBool (Llist : List (Finset U)) (L : Finset (Finset U)) (B : Finset U) : Bool :=
  decide (B ∈ L) && Llist.all (fun Y => !decide (B ⊆ Y) || decide (Y = B))

/-- Computable test for an exchange witness `y ∈ B \ A`. -/
def hasExchangeWitnessBool (elems : List U) (L : Finset (Finset U))
    (A B : Finset U) (x : U) : Bool :=
  elems.any (fun y => decide (y ∈ B) && decide (y ∉ A) &&
    decide (insert y A ∈ L) && decide (insert x (B.erase y) ∈ L))

/-- Computable search for a triple `(A, B, x)` violating the exchange clause of
`StrongExchange`. -/
def findBadTriple (elems : List U) (Llist : List (Finset U)) :
    Option (Finset U × Finset U × U) :=
  let L := Llist.toFinset
  let comps := Llist.filter (isCompleteBool Llist L)
  firstSome (fun A =>
    firstSome (fun B =>
      if A ⊆ B then
        firstSome (fun x =>
          if x ∉ B ∧ insert x A ∈ L ∧ !hasExchangeWitnessBool elems L A B x then
            some (A, B, x)
          else none) elems
      else none) comps) Llist

/-- Computation: Decides `StrongExchange` for a listed family `Llist` on a listed
finite universe `elems`. Returns `none` when `StrongExchange` holds, and returns
`some w` with an explicit rational weight `w : U → ℚ` on which greedy fails when
`StrongExchange` does not hold. -/
def findCounterexampleWeight (elems : List U) (Llist : List (Finset U)) :
    Option (U → ℚ) :=
  let L := Llist.toFinset
  if Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) then
    some (fun _ => (0 : ℚ))
  else
    let comps := Llist.filter (isCompleteBool Llist L)
    if comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) then
      some (fun _ => (1 : ℚ))
    else
      match findBadTriple elems Llist with
      | none => none
      | some (A, B, x) =>
        let S := B.filter (fun y => y ∉ A ∧ insert y A ∈ L)
        some (fun u => if u ∈ B \ S then (0 : ℚ) else if u ∈ insert x S then 1 else 2)

lemma isLocallyMaxBool_eq_true_iff {elems : List U} (helems : ∀ u, u ∈ elems)
    (L : Finset (Finset U)) (X : Finset U) :
    isLocallyMaxBool elems L X = true ↔ IsLocallyMaximal L X := by
  unfold isLocallyMaxBool IsLocallyMaximal
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hX, hall⟩
    refine ⟨hX, fun x hx => ?_⟩
    rcases hall x (helems x) with hx' | hnot
    · exact absurd hx' hx
    · exact hnot
  · rintro ⟨hX, hall⟩
    refine ⟨hX, fun x _ => ?_⟩
    by_cases hx : x ∈ X
    · exact Or.inl hx
    · exact Or.inr (hall x hx)

lemma isCompleteBool_eq_true_iff (Llist : List (Finset U)) (B : Finset U) :
    isCompleteBool Llist Llist.toFinset B = true ↔ IsComplete Llist.toFinset B := by
  unfold isCompleteBool IsComplete
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hB, hall⟩
    refine ⟨hB, fun Y hY hBY => ?_⟩
    rcases hall Y (List.mem_toFinset.mp hY) with hnot | heq
    · exact absurd hBY hnot
    · exact heq
  · rintro ⟨hB, hall⟩
    refine ⟨hB, fun Y hY => ?_⟩
    by_cases hBY : B ⊆ Y
    · exact Or.inr (hall Y (List.mem_toFinset.mpr hY) hBY)
    · exact Or.inl hBY

lemma hasExchangeWitnessBool_eq_true_iff {elems : List U} (helems : ∀ u, u ∈ elems)
    (L : Finset (Finset U)) (A B : Finset U) (x : U) :
    hasExchangeWitnessBool elems L A B x = true ↔
      ∃ y ∈ B \ A, insert y A ∈ L ∧ insert x (B.erase y) ∈ L := by
  unfold hasExchangeWitnessBool
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_sdiff]
  constructor
  · rintro ⟨y, _, ⟨⟨⟨hyB, hyA⟩, hyA_mem⟩, hswap⟩⟩
    exact ⟨y, ⟨hyB, hyA⟩, hyA_mem, hswap⟩
  · rintro ⟨y, ⟨hyB, hyA⟩, hyA_mem, hswap⟩
    exact ⟨y, helems y, ⟨⟨⟨hyB, hyA⟩, hyA_mem⟩, hswap⟩⟩

lemma findBadTriple_eq_none_iff {elems : List U} (helems : ∀ u, u ∈ elems)
    (Llist : List (Finset U)) :
    findBadTriple elems Llist = none ↔
      ∀ A ∈ Llist.toFinset, ∀ B ∈ Llist.toFinset, IsComplete Llist.toFinset B → A ⊆ B →
        ∀ x : U, x ∉ B → insert x A ∈ Llist.toFinset →
          ∃ y ∈ B \ A, insert y A ∈ Llist.toFinset ∧ insert x (B.erase y) ∈ Llist.toFinset := by
  unfold findBadTriple
  rw [firstSome_eq_none_iff]
  constructor
  · intro h A hA B hBmem hB hAB x hxB hxA
    have h1 := h A (List.mem_toFinset.mp hA)
    rw [firstSome_eq_none_iff] at h1
    have hBfilt : B ∈ Llist.filter (isCompleteBool Llist Llist.toFinset) :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp hBmem, (isCompleteBool_eq_true_iff Llist B).mpr hB⟩
    have h2 := h1 B hBfilt
    simp only [hAB, ↓reduceIte] at h2
    rw [firstSome_eq_none_iff] at h2
    have h3 := h2 x (helems x)
    by_contra hno
    have hbf : hasExchangeWitnessBool elems Llist.toFinset A B x = false := by
      cases hval : hasExchangeWitnessBool elems Llist.toFinset A B x
      · rfl
      · exact absurd ((hasExchangeWitnessBool_eq_true_iff helems _ _ _ _).mp hval) hno
    simp [hxB, hxA, hbf] at h3
  · intro h A hA
    rw [firstSome_eq_none_iff]
    intro B hBfilt
    have hBmem : B ∈ Llist.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hBfilt).1
    have hB : IsComplete Llist.toFinset B :=
      (isCompleteBool_eq_true_iff Llist B).mp (List.mem_filter.mp hBfilt).2
    split_ifs with hAB
    · rw [firstSome_eq_none_iff]
      intro x _
      split_ifs with hcond
      · rcases hcond with ⟨hxB, hxA, hneg⟩
        have hwit := h A (List.mem_toFinset.mpr hA) B hBmem hB hAB x hxB hxA
        have htrue := (hasExchangeWitnessBool_eq_true_iff helems _ _ _ _).mpr hwit
        simp [htrue] at hneg
      · rfl
    · rfl

lemma findBadTriple_eq_some {elems : List U} (helems : ∀ u, u ∈ elems)
    {Llist : List (Finset U)} {A B : Finset U} {x : U}
    (h : findBadTriple elems Llist = some (A, B, x)) :
    A ∈ Llist.toFinset ∧ IsComplete Llist.toFinset B ∧ A ⊆ B ∧ x ∉ B ∧
      insert x A ∈ Llist.toFinset ∧
      ∀ y ∈ B \ A, insert y A ∈ Llist.toFinset → insert x (B.erase y) ∉ Llist.toFinset := by
  unfold findBadTriple at h
  obtain ⟨A', hA'mem, h1⟩ := firstSome_eq_some _ h
  obtain ⟨B', hB'filt, h2⟩ := firstSome_eq_some _ h1
  split_ifs at h2 with hAB'
  obtain ⟨x', _, h3⟩ := firstSome_eq_some _ h2
  split_ifs at h3 with hcond
  cases h3
  rcases hcond with ⟨hxB, hxA, hneg⟩
  have hB : IsComplete Llist.toFinset B :=
    (isCompleteBool_eq_true_iff Llist B).mp (List.mem_filter.mp hB'filt).2
  refine ⟨List.mem_toFinset.mpr hA'mem, hB, hAB', hxB, hxA, fun y hy hy_ins hswap => ?_⟩
  have htrue := (hasExchangeWitnessBool_eq_true_iff helems _ _ _ _).mpr ⟨y, hy, hy_ins, hswap⟩
  simp [htrue] at hneg

/-- Decision equivalence for `findCounterexampleWeight`: it returns `none` if and
only if `StrongExchange Llist.toFinset` holds. -/
theorem findCounterexampleWeight_eq_none_iff_strongExchange
    {elems : List U} (helems : ∀ u, u ∈ elems) (Llist : List (Finset U)) :
    findCounterexampleWeight elems Llist = none ↔ StrongExchange Llist.toFinset := by
  unfold findCounterexampleWeight
  set L := Llist.toFinset
  set comps := Llist.filter (isCompleteBool Llist L)
  have hcheck1 :
      Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) = false ↔
        ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X := by
    rw [Bool.eq_false_iff, ne_eq]
    dsimp only [L]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      isLocallyMaxBool_eq_true_iff helems, Bool.eq_false_iff, ne_eq, isCompleteBool_eq_true_iff]
    constructor
    · intro h X hX hXloc
      by_contra hnc
      exact h ⟨X, List.mem_toFinset.mp hX, hXloc, hnc⟩
    · rintro h ⟨X, hX, hXloc, hnc⟩
      exact hnc (h X (List.mem_toFinset.mpr hX) hXloc)
  have hcheck2 :
      comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) = false ↔
        ∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card := by
    rw [Bool.eq_false_iff, ne_eq]
    dsimp only [L, comps]
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_filter,
      isCompleteBool_eq_true_iff]
    constructor
    · intro h B₁ hB₁m B₂ hB₂m hB₁ hB₂
      by_contra hne
      exact h ⟨B₁, ⟨List.mem_toFinset.mp hB₁m, hB₁⟩, B₂, ⟨List.mem_toFinset.mp hB₂m, hB₂⟩, hne⟩
    · rintro h ⟨B₁, ⟨hB₁m, hB₁⟩, B₂, ⟨hB₂m, hB₂⟩, hne⟩
      exact hne (h B₁ (List.mem_toFinset.mpr hB₁m) B₂ (List.mem_toFinset.mpr hB₂m) hB₁ hB₂)
  by_cases hc1 : Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) = true
  · simp only [hc1, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro hse
      have hf := hcheck1.mpr hse.1
      rw [hf] at hc1; cases hc1
  · have hc1f : Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) = false :=
      Bool.eq_false_iff.mpr hc1
    simp only [L, hc1f, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) = true
    · simp only [comps, L, hc2, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro hse
        have hf := hcheck2.mpr hse.2.1
        rw [hf] at hc2; cases hc2
    · have hc2f : comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) = false :=
        Bool.eq_false_iff.mpr hc2
      simp only [comps, L, hc2f, Bool.false_eq_true, ↓reduceIte]
      cases hbt : findBadTriple elems Llist with
      | none =>
        simp only [true_iff]
        exact ⟨hcheck1.mp hc1f, hcheck2.mp hc2f, (findBadTriple_eq_none_iff helems Llist).mp hbt⟩
      | some t =>
        rcases t with ⟨A, B, x⟩
        constructor
        · intro h; cases h
        · intro hse
          have hnone := (findBadTriple_eq_none_iff helems Llist).mpr hse.2.2
          rw [hnone] at hbt; cases hbt

/-- Soundness of `findCounterexampleWeight`: returning `none` guarantees greedy
optimality for all weights. -/
theorem findCounterexampleWeight_sound [Fintype U]
    {elems : List U} (helems : ∀ u, u ∈ elems) (Llist : List (Finset U))
    (h : findCounterexampleWeight elems Llist = none) :
    GreedyOptimal Llist.toFinset :=
  strongExchange_imp_greedyOptimal
    ((findCounterexampleWeight_eq_none_iff_strongExchange helems Llist).mp h)

/-- Completeness / Witness validity of `findCounterexampleWeight`: whenever it
returns `some w` on an accessible family containing `∅`, greedy genuinely fails
on the returned weight `w`. -/
theorem findCounterexampleWeight_counterexample [Fintype U]
    {elems : List U} (helems : ∀ u, u ∈ elems) {Llist : List (Finset U)}
    (h0 : ∅ ∈ Llist.toFinset) (hacc : IsAccessible Llist.toFinset)
    {w : U → ℚ} (h : findCounterexampleWeight elems Llist = some w) :
    ¬ GreedyOptimalFor Llist.toFinset w := by
  unfold findCounterexampleWeight at h
  set L := Llist.toFinset
  set comps := Llist.filter (isCompleteBool Llist L)
  by_cases hc1 : Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) = true
  · simp only [hc1, ↓reduceIte, Option.some.injEq] at h
    subst h
    rw [List.any_eq_true] at hc1
    obtain ⟨X, hXm, hcond⟩ := hc1
    dsimp only [L] at hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      isLocallyMaxBool_eq_true_iff helems, isCompleteBool_eq_true_iff] at hcond
    rcases hcond with ⟨hXloc, hXnc⟩
    intro hopt
    have hpref := accessible_greedyPrefix_of_global_min (w := fun _ => (0 : ℚ)) h0 hacc
      (List.mem_toFinset.mpr hXm) (fun _ _ _ => le_rfl)
    exact hXnc (hopt X ⟨hpref, hXloc⟩).1
  · have hc1f : Llist.any (fun X => isLocallyMaxBool elems L X && !isCompleteBool Llist L X) = false :=
      Bool.eq_false_iff.mpr hc1
    simp only [L, hc1f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hc2 : comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) = true
    · simp only [comps, L, hc2, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [List.any_eq_true] at hc2
      obtain ⟨B₁, hB₁f, hinner⟩ := hc2
      rw [List.any_eq_true] at hinner
      obtain ⟨B₂, hB₂f, hne⟩ := hinner
      simp only [decide_eq_true_eq] at hne
      have hB₁ : IsComplete L B₁ := (isCompleteBool_eq_true_iff Llist B₁).mp (List.mem_filter.mp hB₁f).2
      have hB₂ : IsComplete L B₂ := (isCompleteBool_eq_true_iff Llist B₂).mp (List.mem_filter.mp hB₂f).2
      intro hopt
      have hrun1 : GreedyRun L (fun _ => (1 : ℚ)) B₁ :=
        ⟨accessible_greedyPrefix_of_global_min h0 hacc hB₁.1 (fun _ _ _ => le_rfl),
         complete_imp_locallyMaximal hB₁⟩
      have hrun2 : GreedyRun L (fun _ => (1 : ℚ)) B₂ :=
        ⟨accessible_greedyPrefix_of_global_min h0 hacc hB₂.1 (fun _ _ _ => le_rfl),
         complete_imp_locallyMaximal hB₂⟩
      have hle1 := (hopt B₁ hrun1).2 B₂ hB₂
      have hle2 := (hopt B₂ hrun2).2 B₁ hB₁
      rw [totalWeight_const, totalWeight_const, mul_one, mul_one] at hle1 hle2
      have hq : (B₁.card : ℚ) = (B₂.card : ℚ) := le_antisymm hle1 hle2
      exact hne (by exact_mod_cast hq)
    · have hc2f : comps.any (fun B₁ => comps.any (fun B₂ => decide (B₁.card ≠ B₂.card))) = false :=
        Bool.eq_false_iff.mpr hc2
      simp only [comps, L, hc2f, Bool.false_eq_true, ↓reduceIte] at h
      have hcard_eq : ∀ B₁ B₂, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card := by
        intro B₁ B₂ hB₁ hB₂
        by_contra hne
        have htrue : comps.any (fun C₁ => comps.any (fun C₂ => decide (C₁.card ≠ C₂.card))) = true := by
          rw [List.any_eq_true]
          refine ⟨B₁, List.mem_filter.mpr
            ⟨List.mem_toFinset.mp hB₁.1, (isCompleteBool_eq_true_iff Llist B₁).mpr hB₁⟩, ?_⟩
          rw [List.any_eq_true]
          exact ⟨B₂, List.mem_filter.mpr
            ⟨List.mem_toFinset.mp hB₂.1, (isCompleteBool_eq_true_iff Llist B₂).mpr hB₂⟩,
            decide_eq_true_eq.mpr hne⟩
        rw [hc2f] at htrue; cases htrue
      cases hbt : findBadTriple elems Llist with
      | none => rw [hbt] at h; cases h
      | some t =>
        rcases t with ⟨A, B, x⟩
        rw [hbt] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hA, hB, hAB, hxB, hxA_mem, hno⟩ := findBadTriple_eq_some helems hbt
        let S := B.filter (fun y => y ∉ A ∧ insert y A ∈ L)
        have hSB : S ⊆ B := Finset.filter_subset _ B
        let w : U → ℚ := fun u => if u ∈ B \ S then (0 : ℚ) else if u ∈ insert x S then 1 else 2
        have hAS : A ⊆ B \ S := by
          intro u huA
          refine Finset.mem_sdiff.mpr ⟨hAB huA, fun huS => ?_⟩
          exact (Finset.mem_filter.mp huS).2.1 huA
        have hprefA : GreedyPrefix L w A :=
          accessible_greedyPrefix_of_global_min h0 hacc hA (fun u huA v => by
            have : w u = 0 := by dsimp only [w]; rw [if_pos (hAS huA)]
            rw [this]; dsimp only [w]; split_ifs <;> norm_num)
        have hxA : x ∉ A := fun hxA' => hxB (hAB hxA')
        have hx_not_BS : x ∉ B \ S := fun hxBS => hxB (Finset.mem_sdiff.mp hxBS).1
        have hpref_xA : GreedyPrefix L w (insert x A) := by
          apply GreedyPrefix.step hprefA hxA hxA_mem
          intro y hyA hy_mem
          have hy_not_BS : y ∉ B \ S := by
            intro hyBS
            have hyS : y ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hyBS).1, hyA, hy_mem⟩
            exact (Finset.mem_sdiff.mp hyBS).2 hyS
          have hwx : w x = 1 := by
            dsimp only [w]
            rw [if_neg hx_not_BS, if_pos (Finset.mem_insert_self x S)]
          rw [hwx]
          dsimp only [w]
          rw [if_neg hy_not_BS]
          split_ifs <;> norm_num
        obtain ⟨G, hGrun, hxG⟩ := greedyPrefix_extend_to_run hpref_xA
        intro hopt
        obtain ⟨hGcomp, hGw_le⟩ := hopt G hGrun
        have hle := hGw_le B hB
        have hGB_card := hcard_eq G B hGcomp hB
        have hidG := totalWeight_three_level (G := G) hSB hxB
        have hidB := totalWeight_three_level (G := B) hSB hxB
        have hB_inter : B ∩ (B \ S) = B \ S := by
          ext u; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hB_sdiff : B \ insert x B = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert x B)
        rw [hB_inter, hB_sdiff, Finset.card_empty, Nat.cast_zero, add_zero] at hidB
        have hle_inter : (G ∩ (B \ S)).card ≤ (B \ S).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hle_inter_q : ((G ∩ (B \ S)).card : ℚ) ≤ ((B \ S).card : ℚ) := by
          exact_mod_cast hle_inter
        have hcard_q : (G.card : ℚ) = (B.card : ℚ) := by exact_mod_cast hGB_card
        have hsdiff_nonneg : (0 : ℚ) ≤ ((G \ insert x B).card : ℚ) := Nat.cast_nonneg _
        have heq_inter_q : ((G ∩ (B \ S)).card : ℚ) = ((B \ S).card : ℚ) := by linarith
        have heq_sdiff_q : ((G \ insert x B).card : ℚ) = 0 := by linarith
        have heq_inter : (G ∩ (B \ S)).card = (B \ S).card := by exact_mod_cast heq_inter_q
        have heq_sdiff : (G \ insert x B).card = 0 := by exact_mod_cast heq_sdiff_q
        have hBS_sub : B \ S ⊆ G := by
          have hle_inter' : (B \ S).card ≤ (G ∩ (B \ S)).card := by rw [heq_inter]
          have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle_inter'
          intro u hu
          have : u ∈ G ∩ (B \ S) := hEq.symm ▸ hu
          exact (Finset.mem_inter.mp this).1
        have hG_sub : G ⊆ insert x B := by
          intro u hu
          by_contra hu'
          have : 0 < (G \ insert x B).card := Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, hu'⟩⟩
          omega
        obtain ⟨y, hyB, hGeq⟩ := exists_erase_eq_of_subset_insert hGB_card
          (hxG (Finset.mem_insert_self x A)) hxB hG_sub
        have hy_not_G : y ∉ G := by
          rw [hGeq]
          intro hy_in
          rcases Finset.mem_insert.mp hy_in with hyx | hy_er
          · exact hxB (hyx ▸ hyB)
          · exact (Finset.mem_erase.mp hy_er).1 rfl
        have hyS : y ∈ S := by
          by_contra hyS'
          exact hy_not_G (hBS_sub (Finset.mem_sdiff.mpr ⟨hyB, hyS'⟩))
        have hy_sdiff : y ∈ B \ A := Finset.mem_sdiff.mpr ⟨hyB, (Finset.mem_filter.mp hyS).2.1⟩
        exact hno y hy_sdiff (Finset.mem_filter.mp hyS).2.2 (hGeq ▸ hGcomp.1)

end ComputableDecisionProcedure

section DegenerateCases

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Degenerate case 1: `L = {∅}` is hereditary, accessible, satisfies both
`StrongExchange` and `BottleneckAugmentation`, and greedy is optimal for both
sum and bottleneck weights. -/
theorem degenerate_singleton_empty :
    IsHereditary ({∅} : Finset (Finset U)) ∧
    IsAccessible ({∅} : Finset (Finset U)) ∧
    StrongExchange ({∅} : Finset (Finset U)) ∧
    BottleneckAugmentation ({∅} : Finset (Finset U)) ∧
    GreedyOptimal ({∅} : Finset (Finset U)) ∧
    GreedyBottleneckOptimal ({∅} : Finset (Finset U)) := by
  have hher : IsHereditary ({∅} : Finset (Finset U)) := by
    intro X hX Y hYX
    rw [Finset.mem_singleton] at hX ⊢
    subst hX
    exact Finset.subset_empty.mp hYX
  have hacc := hereditary_imp_accessible hher
  have hmat : MatroidExchange ({∅} : Finset (Finset U)) := by
    intro X hX Y hY hlt
    rw [Finset.mem_singleton] at hX hY
    subst hX; subst hY
    simp at hlt
  have hse := hereditary_matroidExchange_imp_strongExchange hher hmat
  have hba := strongExchange_imp_bottleneckAugmentation (by simp) hacc hse
  exact ⟨hher, hacc, hse, hba,
    strongExchange_imp_greedyOptimal hse,
    bottleneckAugmentation_imp_greedyBottleneckOptimal hba⟩

/-- Degenerate case 2: Empty ground type `U`. Any family containing `∅` equals `{∅}`
and satisfies every optimality property. -/
theorem degenerate_empty_carrier [IsEmpty U] {L : Finset (Finset U)} (h0 : ∅ ∈ L) :
    L = {∅} ∧ IsAccessible L ∧ StrongExchange L ∧
    GreedyOptimal L ∧ GreedyBottleneckOptimal L := by
  have hEq : L = {∅} := by
    ext X
    rw [Finset.mem_singleton]
    have hXe : X = ∅ := Finset.eq_empty_of_isEmpty X
    subst hXe
    exact ⟨fun _ => rfl, fun _ => h0⟩
  subst hEq
  obtain ⟨_, hacc, hse, _, hopt, hbopt⟩ := degenerate_singleton_empty (U := U)
  exact ⟨rfl, hacc, hse, hopt, hbopt⟩

/-- Degenerate case 3a (Equal weights `c = 0`): For an accessible family with
`∅ ∈ L`, greedy is optimal for the all-zero weight iff every locally maximal
state is complete. -/
theorem degenerate_zero_weights_iff {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) :
    GreedyOptimalFor L (fun _ => (0 : ℚ)) ↔
      (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) := by
  constructor
  · intro h X hX hXloc
    have hpref := accessible_greedyPrefix_of_global_min (w := fun _ => (0 : ℚ)) h0 hacc hX
      (fun _ _ _ => le_rfl)
    exact (h X ⟨hpref, hXloc⟩).1
  · intro h G ⟨hGpref, hGloc⟩
    refine ⟨h G (greedyPrefix_mem hGpref) hGloc, fun B _ => ?_⟩
    simp [totalWeight_const]

/-- Degenerate case 3b (Equal nonzero weights `c ≠ 0`): For an accessible family
with `∅ ∈ L`, greedy is optimal for a constant weight `c ≠ 0` iff every locally
maximal state is complete and all complete states have the same cardinality. -/
theorem degenerate_equal_nonzero_weights_iff {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L) {c : ℚ} (hc : c ≠ 0) :
    GreedyOptimalFor L (fun _ => c) ↔
      (∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X) ∧
      (∀ B₁ ∈ L, ∀ B₂ ∈ L, IsComplete L B₁ → IsComplete L B₂ → B₁.card = B₂.card) := by
  constructor
  · intro h
    have hloc : ∀ X ∈ L, IsLocallyMaximal L X → IsComplete L X := by
      intro X hX hXloc
      have hpref := accessible_greedyPrefix_of_global_min (w := fun _ => c) h0 hacc hX
        (fun _ _ _ => le_rfl)
      exact (h X ⟨hpref, hXloc⟩).1
    refine ⟨hloc, fun B₁ _ B₂ _ hB₁ hB₂ => ?_⟩
    have hrun1 : GreedyRun L (fun _ => c) B₁ :=
      ⟨accessible_greedyPrefix_of_global_min h0 hacc hB₁.1 (fun _ _ _ => le_rfl),
       complete_imp_locallyMaximal hB₁⟩
    have hrun2 : GreedyRun L (fun _ => c) B₂ :=
      ⟨accessible_greedyPrefix_of_global_min h0 hacc hB₂.1 (fun _ _ _ => le_rfl),
       complete_imp_locallyMaximal hB₂⟩
    have hle1 := (h B₁ hrun1).2 B₂ hB₂
    have hle2 := (h B₂ hrun2).2 B₁ hB₁
    rw [totalWeight_const, totalWeight_const] at hle1 hle2
    have heq : (B₁.card : ℚ) * c = (B₂.card : ℚ) * c := le_antisymm hle1 hle2
    have hq : (B₁.card : ℚ) = (B₂.card : ℚ) := mul_right_cancel₀ hc heq
    exact_mod_cast hq
  · rintro ⟨hloc, hcard⟩ G ⟨hGpref, hGloc⟩
    have hGcomp := hloc G (greedyPrefix_mem hGpref) hGloc
    refine ⟨hGcomp, fun B hB => ?_⟩
    rw [totalWeight_const, totalWeight_const, hcard G hGcomp.1 B hB.1 hGcomp hB]

/-- Degenerate case 4: Complete states of different sizes obstruct BOTH sum
optimality and bottleneck optimality on any accessible family with `∅ ∈ L`. -/
theorem degenerate_different_complete_sizes {L : Finset (Finset U)}
    (h0 : ∅ ∈ L) (hacc : IsAccessible L)
    {B₁ B₂ : Finset U} (hB₁ : IsComplete L B₁) (hB₂ : IsComplete L B₂)
    (hne : B₁.card ≠ B₂.card) :
    ¬ GreedyOptimal L ∧ ¬ GreedyBottleneckOptimal L := by
  constructor
  · intro hopt
    have hse := (accessible_greedyOptimal_iff_strongExchange h0 hacc).mp hopt
    exact hne (hse.2.1 B₁ hB₁.1 B₂ hB₂.1 hB₁ hB₂)
  · intro hbopt
    have hba := (accessible_greedyBottleneckOptimal_iff_bottleneckAugmentation h0 hacc).mp hbopt
    exact hne (bottleneckAugmentation_equal_card hacc hba hB₁ hB₂)

end DegenerateCases

section ConcreteInstancesAndCountermodels

/-- Concrete 2-element capability universe. -/
inductive Cap2
  | a | b
  deriving DecidableEq, Repr

instance : Fintype Cap2 :=
  ⟨{Cap2.a, Cap2.b}, by intro x; cases x <;> simp⟩

/-- Concrete 3-element capability universe. -/
inductive Cap3
  | a | b | c
  deriving DecidableEq, Repr

instance : Fintype Cap3 :=
  ⟨{Cap3.a, Cap3.b, Cap3.c}, by intro x; cases x <;> simp⟩

/-- Concrete 4-element capability universe. -/
inductive Cap4
  | a | b | c | d
  deriving DecidableEq, Repr

instance : Fintype Cap4 :=
  ⟨{Cap4.a, Cap4.b, Cap4.c, Cap4.d}, by intro x; cases x <;> simp⟩

/-- Positive non-hereditary instance for Target 2: `a` is a prerequisite for `b`
and `c`, yet greedy is sum-optimal for every weight. -/
def L_nonhered_SE : Finset (Finset Cap3) :=
  {∅, {Cap3.a}, {Cap3.a, Cap3.b}, {Cap3.a, Cap3.c}}

theorem L_nonhered_SE_props :
    ∅ ∈ L_nonhered_SE ∧ IsAccessible L_nonhered_SE ∧ ¬ IsHereditary L_nonhered_SE ∧
    StrongExchange L_nonhered_SE ∧ GreedyOptimal L_nonhered_SE := by
  have h0 : ∅ ∈ L_nonhered_SE := by decide
  have hacc : IsAccessible L_nonhered_SE := by decide
  have hnot_her : ¬ IsHereditary L_nonhered_SE := by
    intro h
    have hmem : ({Cap3.b} : Finset Cap3) ∈ L_nonhered_SE :=
      h {Cap3.a, Cap3.b} (by decide) {Cap3.b} (by decide)
    exact absurd hmem (by decide)
  have hse : StrongExchange L_nonhered_SE := by decide
  exact ⟨h0, hacc, hnot_her, hse, strongExchange_imp_greedyOptimal hse⟩

/-- Non-greedoid sum-optimal accessible family: proves that the exact class of
Target 2 (`StrongExchange`) is NOT contained in greedoids! -/
def L_nongreedoid_SE : Finset (Finset Cap4) :=
  {∅, {Cap4.a}, {Cap4.b}, {Cap4.b, Cap4.c}, {Cap4.a, Cap4.d},
   {Cap4.a, Cap4.c, Cap4.d}, {Cap4.b, Cap4.c, Cap4.d}}

theorem L_nongreedoid_SE_props :
    ∅ ∈ L_nongreedoid_SE ∧ IsAccessible L_nongreedoid_SE ∧ ¬ IsGreedoid L_nongreedoid_SE ∧
    StrongExchange L_nongreedoid_SE ∧ GreedyOptimal L_nongreedoid_SE := by
  have h0 : ∅ ∈ L_nongreedoid_SE := by decide
  have hacc : IsAccessible L_nongreedoid_SE := by decide
  have hnot_gr : ¬ IsGreedoid L_nongreedoid_SE := by decide
  have hse : StrongExchange L_nongreedoid_SE := by decide
  exact ⟨h0, hacc, hnot_gr, hse, strongExchange_imp_greedyOptimal hse⟩

/-- Countermodel 1 & Countermodel 3: An accessible family where every complete
state has size 2, greedy is optimal for the largest single weight (bottleneck),
and greedy fails for the sum (with tight approximation ratio 2). -/
def L_bottleneck_not_sum : Finset (Finset Cap3) :=
  {∅, {Cap3.a}, {Cap3.b}, {Cap3.a, Cap3.b}, {Cap3.a, Cap3.c}}

def w_fail_cap3 : Cap3 → ℚ
  | .a => 2
  | .b => 1
  | .c => 0

theorem countermodel_bottleneck_not_sum :
    ∅ ∈ L_bottleneck_not_sum ∧
    IsAccessible L_bottleneck_not_sum ∧
    (∀ B₁ ∈ L_bottleneck_not_sum, ∀ B₂ ∈ L_bottleneck_not_sum,
      IsComplete L_bottleneck_not_sum B₁ → IsComplete L_bottleneck_not_sum B₂ →
      B₁.card = B₂.card) ∧
    BottleneckAugmentation L_bottleneck_not_sum ∧
    GreedyBottleneckOptimal L_bottleneck_not_sum ∧
    ¬ StrongExchange L_bottleneck_not_sum ∧
    ¬ GreedyOptimalFor L_bottleneck_not_sum w_fail_cap3 ∧
    ¬ GreedyOptimal L_bottleneck_not_sum := by
  have h0 : ∅ ∈ L_bottleneck_not_sum := by decide
  have hacc : IsAccessible L_bottleneck_not_sum := by decide
  have hcard : ∀ B₁ ∈ L_bottleneck_not_sum, ∀ B₂ ∈ L_bottleneck_not_sum,
      IsComplete L_bottleneck_not_sum B₁ → IsComplete L_bottleneck_not_sum B₂ →
      B₁.card = B₂.card := by decide
  have hba : BottleneckAugmentation L_bottleneck_not_sum := by decide
  have hbopt : GreedyBottleneckOptimal L_bottleneck_not_sum :=
    bottleneckAugmentation_imp_greedyBottleneckOptimal hba
  have hnot_se : ¬ StrongExchange L_bottleneck_not_sum := by decide
  have hfail_w : ¬ GreedyOptimalFor L_bottleneck_not_sum w_fail_cap3 := by
    intro hopt
    have hp0 : GreedyPrefix L_bottleneck_not_sum w_fail_cap3 ∅ := GreedyPrefix.empty h0
    have hp1 : GreedyPrefix L_bottleneck_not_sum w_fail_cap3 {Cap3.b} := by
      have := GreedyPrefix.step hp0 (by simp : Cap3.b ∉ (∅ : Finset Cap3)) (by decide)
        (fun y _ hy => by
          cases y
          · dsimp [w_fail_cap3]; norm_num
          · dsimp [w_fail_cap3]; norm_num
          · exact absurd hy (by decide))
      simpa using this
    have hp2 : GreedyPrefix L_bottleneck_not_sum w_fail_cap3 {Cap3.a, Cap3.b} := by
      have := GreedyPrefix.step hp1 (by decide : Cap3.a ∉ ({Cap3.b} : Finset Cap3)) (by decide)
        (fun y hy hy_mem => by
          cases y
          · dsimp [w_fail_cap3]; norm_num
          · exact absurd (Finset.mem_singleton_self _) hy
          · exact absurd hy_mem (by decide))
      simpa using this
    have hloc : IsLocallyMaximal L_bottleneck_not_sum {Cap3.a, Cap3.b} := by decide
    have hcomp_ac : IsComplete L_bottleneck_not_sum {Cap3.a, Cap3.c} := by decide
    have hle := (hopt {Cap3.a, Cap3.b} ⟨hp2, hloc⟩).2 {Cap3.a, Cap3.c} hcomp_ac
    have hsum1 : totalWeight w_fail_cap3 {Cap3.a, Cap3.b} = 3 := by
      simp [totalWeight, w_fail_cap3]
    have hsum2 : totalWeight w_fail_cap3 {Cap3.a, Cap3.c} = 2 := by
      simp [totalWeight, w_fail_cap3]
    linarith
  exact ⟨h0, hacc, hcard, hba, hbopt, hnot_se, hfail_w, fun h => hfail_w (h w_fail_cap3)⟩

/-- Tightness of `approxFactor` on `L_bottleneck_not_sum`: `approxFactor = 2`,
attained by `w = (1, 1, 0)`. -/
theorem approxFactor_tight_example :
    exchangeDeficiency L_bottleneck_not_sum = 1 ∧ approxFactor L_bottleneck_not_sum = 2 := by
  have hdef : exchangeDeficiency L_bottleneck_not_sum = 1 := by decide
  refine ⟨hdef, ?_⟩
  unfold approxFactor
  rw [hdef]
  norm_num

/-- Countermodel 1b (hereditary version): An accessible hereditary family where
every complete state has size 2 and greedy fails. -/
def L_hered_eq_card_fail : Finset (Finset Cap4) :=
  {∅, {Cap4.a}, {Cap4.b}, {Cap4.c}, {Cap4.d}, {Cap4.a, Cap4.b}, {Cap4.c, Cap4.d}}

theorem countermodel_hered_eq_card_fail :
    ∅ ∈ L_hered_eq_card_fail ∧
    IsHereditary L_hered_eq_card_fail ∧
    IsAccessible L_hered_eq_card_fail ∧
    (∀ B₁ ∈ L_hered_eq_card_fail, ∀ B₂ ∈ L_hered_eq_card_fail,
      IsComplete L_hered_eq_card_fail B₁ → IsComplete L_hered_eq_card_fail B₂ →
      B₁.card = B₂.card) ∧
    ¬ MatroidExchange L_hered_eq_card_fail ∧
    ¬ GreedyOptimal L_hered_eq_card_fail := by
  have h0 : ∅ ∈ L_hered_eq_card_fail := by decide
  have hher : IsHereditary L_hered_eq_card_fail := by
    intro X hX Y hYX
    have hpow : Y ∈ X.powerset := Finset.mem_powerset.mpr hYX
    have hall : ∀ A ∈ L_hered_eq_card_fail, ∀ B ∈ A.powerset, B ∈ L_hered_eq_card_fail := by decide
    exact hall X hX Y hpow
  have hacc := hereditary_imp_accessible hher
  have hcard : ∀ B₁ ∈ L_hered_eq_card_fail, ∀ B₂ ∈ L_hered_eq_card_fail,
      IsComplete L_hered_eq_card_fail B₁ → IsComplete L_hered_eq_card_fail B₂ →
      B₁.card = B₂.card := by decide
  have hnot_mat : ¬ MatroidExchange L_hered_eq_card_fail := by decide
  have hnot_opt : ¬ GreedyOptimal L_hered_eq_card_fail := fun h =>
    hnot_mat ((hereditary_greedyOptimal_iff_matroidExchange h0 hher).mp h)
  exact ⟨h0, hher, hacc, hcard, hnot_mat, hnot_opt⟩

/-- Countermodel 2: A prerequisite partial order on `Cap3` (`a ≤ c`, `b` free).
Choosing up to `k = 2` capabilities respecting the prerequisite order yields
`L_bottleneck_not_sum`, where greedy fails. -/
def cap3PrereqLe : Cap3 → Cap3 → Prop
  | .a, .a => True
  | .a, .c => True
  | .b, .b => True
  | .c, .c => True
  | _, _ => False

instance : DecidableRel cap3PrereqLe := fun x y => by
  cases x <;> cases y <;> unfold cap3PrereqLe <;> infer_instance

instance instPartialOrderCap3 : PartialOrder Cap3 where
  le := cap3PrereqLe
  le_refl := by intro x; cases x <;> trivial
  le_trans := by intro x y z hxy hyz; cases x <;> cases y <;> cases z <;> simp_all [cap3PrereqLe]
  le_antisymm := by intro x y hxy hyx; cases x <;> cases y <;> simp_all [cap3PrereqLe]

instance : DecidableRel (· ≤ · : Cap3 → Cap3 → Prop) :=
  inferInstanceAs (DecidableRel cap3PrereqLe)

/-- Truncated order ideals of a prerequisite partial order: states of size `≤ k`
in which every capability's prerequisites are already acquired. -/
def truncatedOrderIdeals (U : Type*) [Fintype U] [DecidableEq U]
    [PartialOrder U] [DecidableRel (· ≤ · : U → U → Prop)] (k : ℕ) :
    Finset (Finset U) :=
  Finset.univ.filter (fun X => (∀ x ∈ X, ∀ y : U, y ≤ x → y ∈ X) ∧ X.card ≤ k)

theorem countermodel_prerequisite_order_fails :
    truncatedOrderIdeals Cap3 2 = L_bottleneck_not_sum ∧
    ∅ ∈ truncatedOrderIdeals Cap3 2 ∧
    IsAccessible (truncatedOrderIdeals Cap3 2) ∧
    ¬ GreedyOptimal (truncatedOrderIdeals Cap3 2) := by
  have hEq : truncatedOrderIdeals Cap3 2 = L_bottleneck_not_sum := by decide
  rw [hEq]
  exact ⟨rfl, countermodel_bottleneck_not_sum.1, countermodel_bottleneck_not_sum.2.1,
    countermodel_bottleneck_not_sum.2.2.2.2.2.2.2⟩

/-- Target 4 positive and negative obstruction instances on `Cap3`. -/
def O_good : Finset (Finset Cap3) :=
  {{Cap3.a, Cap3.b}, {Cap3.b, Cap3.c}, {Cap3.a, Cap3.c}}

def O_bad : Finset (Finset Cap3) :=
  {{Cap3.a, Cap3.b}, {Cap3.b, Cap3.c}}

theorem target4_instances :
    IsMinimalObstructions O_good ∧
    ObstructionElimination O_good ∧
    GreedyRemovalOptimal (goalOfObstructions O_good) ∧
    IsMinimalObstructions O_bad ∧
    ¬ ObstructionElimination O_bad ∧
    ¬ GreedyRemovalOptimal (goalOfObstructions O_bad) := by
  have hg_min : IsMinimalObstructions O_good := by decide
  have hg_el : ObstructionElimination O_good := by decide
  have hb_min : IsMinimalObstructions O_bad := by decide
  have hb_nel : ¬ ObstructionElimination O_bad := by decide
  exact ⟨hg_min, hg_el, (greedyRemovalOptimal_iff_obstructionElimination hg_min).mpr hg_el,
    hb_min, hb_nel, fun h => hb_nel ((greedyRemovalOptimal_iff_obstructionElimination hb_min).mp h)⟩

/-- Degenerate case 4 concrete instance: accessible family with complete states
of different sizes (`{a}` of size 1 and `{b, c}` of size 2). -/
def L_diff_sizes : Finset (Finset Cap3) :=
  {∅, {Cap3.a}, {Cap3.b}, {Cap3.b, Cap3.c}}

theorem degenerate_diff_sizes_instance :
    ∅ ∈ L_diff_sizes ∧ IsAccessible L_diff_sizes ∧
    IsComplete L_diff_sizes {Cap3.a} ∧ IsComplete L_diff_sizes {Cap3.b, Cap3.c} ∧
    ¬ GreedyOptimal L_diff_sizes ∧ ¬ GreedyBottleneckOptimal L_diff_sizes := by
  have h0 : ∅ ∈ L_diff_sizes := by decide
  have hacc : IsAccessible L_diff_sizes := by decide
  have hB1 : IsComplete L_diff_sizes {Cap3.a} := by decide
  have hB2 : IsComplete L_diff_sizes {Cap3.b, Cap3.c} := by decide
  have hne : ({Cap3.a} : Finset Cap3).card ≠ ({Cap3.b, Cap3.c} : Finset Cap3).card := by decide
  have hfail := degenerate_different_complete_sizes h0 hacc hB1 hB2 hne
  exact ⟨h0, hacc, hB1, hB2, hfail.1, hfail.2⟩

/-- Degenerate case 5a: Non-accessible family `{∅, {a, b}}` where greedy halts at
non-complete `∅`. -/
def L_inacc_stuck : Finset (Finset Cap2) :=
  {∅, {Cap2.a, Cap2.b}}

theorem degenerate_inacc_stuck :
    ∅ ∈ L_inacc_stuck ∧ ¬ IsAccessible L_inacc_stuck ∧
    ¬ GreedyOptimalFor L_inacc_stuck (fun _ => 0) ∧ ¬ GreedyOptimal L_inacc_stuck := by
  have h0 : ∅ ∈ L_inacc_stuck := by decide
  have hnacc : ¬ IsAccessible L_inacc_stuck := by decide
  have hfail : ¬ GreedyOptimalFor L_inacc_stuck (fun _ => 0) := by
    intro hopt
    have hrun : GreedyRun L_inacc_stuck (fun _ => 0) ∅ :=
      ⟨GreedyPrefix.empty h0, by decide⟩
    have hcomp := (hopt ∅ hrun).1
    exact absurd hcomp (by decide)
  exact ⟨h0, hnacc, hfail, fun h => hfail (h (fun _ => 0))⟩

/-- Degenerate case 5b: Non-accessible family where greedy IS optimal for every
weight yet `StrongExchange` FAILS (showing accessibility in Target 2 is essential). -/
def L_inacc_opt_not_SE : Finset (Finset Cap4) :=
  {∅, {Cap4.a}, {Cap4.a, Cap4.b}, {Cap4.a, Cap4.b, Cap4.c},
   {Cap4.a, Cap4.b, Cap4.c, Cap4.d}, {Cap4.c, Cap4.d}}

theorem degenerate_inacc_opt_not_SE :
    ∅ ∈ L_inacc_opt_not_SE ∧ ¬ IsAccessible L_inacc_opt_not_SE ∧
    ¬ StrongExchange L_inacc_opt_not_SE ∧ GreedyOptimal L_inacc_opt_not_SE := by
  have h0 : ∅ ∈ L_inacc_opt_not_SE := by decide
  have hnacc : ¬ IsAccessible L_inacc_opt_not_SE := by decide
  have hnot_se : ¬ StrongExchange L_inacc_opt_not_SE := by decide
  have hopt : GreedyOptimal L_inacc_opt_not_SE := by
    intro w G ⟨hGpref, hGloc⟩
    have hchain : ∀ {X : Finset Cap4}, GreedyPrefix L_inacc_opt_not_SE w X →
        X = ∅ ∨ X = {Cap4.a} ∨ X = {Cap4.a, Cap4.b} ∨
        X = {Cap4.a, Cap4.b, Cap4.c} ∨ X = {Cap4.a, Cap4.b, Cap4.c, Cap4.d} := by
      intro X hX
      induction hX with
      | empty _ => exact Or.inl rfl
      | @step X x _ hx_not hx_mem _ ih =>
        rcases ih with rfl | rfl | rfl | rfl | rfl
        · cases x
          · exact Or.inr (Or.inl (by decide))
          · exact absurd hx_mem (by decide)
          · exact absurd hx_mem (by decide)
          · exact absurd hx_mem (by decide)
        · cases x
          · exact absurd (by simp) hx_not
          · exact Or.inr (Or.inr (Or.inl (by decide)))
          · exact absurd hx_mem (by decide)
          · exact absurd hx_mem (by decide)
        · cases x
          · exact absurd (by simp) hx_not
          · exact absurd (by simp) hx_not
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
          · exact absurd hx_mem (by decide)
        · cases x
          · exact absurd (by simp) hx_not
          · exact absurd (by simp) hx_not
          · exact absurd (by simp) hx_not
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by decide))))
        · cases x <;> exact absurd (by simp) hx_not
    have hGeq : G = {Cap4.a, Cap4.b, Cap4.c, Cap4.d} := by
      rcases hchain hGpref with rfl | rfl | rfl | rfl | rfl
      · exact absurd hGloc (by decide)
      · exact absurd hGloc (by decide)
      · exact absurd hGloc (by decide)
      · exact absurd hGloc (by decide)
      · rfl
    subst hGeq
    refine ⟨by decide, fun B hB => ?_⟩
    have hBeq : B = {Cap4.a, Cap4.b, Cap4.c, Cap4.d} := by
      have hall : ∀ X ∈ L_inacc_opt_not_SE,
          IsComplete L_inacc_opt_not_SE X → X = {Cap4.a, Cap4.b, Cap4.c, Cap4.d} := by decide
      exact hall B hB.1 hB
    rw [hBeq]
  exact ⟨h0, hnacc, hnot_se, hopt⟩

/-- Concrete verification of the computable decision/witness procedure on both
a passing and a failing listed family. -/
def cap3Elems : List Cap3 := [Cap3.a, Cap3.b, Cap3.c]

def L_nonhered_SE_list : List (Finset Cap3) :=
  [∅, {Cap3.a}, {Cap3.a, Cap3.b}, {Cap3.a, Cap3.c}]

def L_bottleneck_not_sum_list : List (Finset Cap3) :=
  [∅, {Cap3.a}, {Cap3.b}, {Cap3.a, Cap3.b}, {Cap3.a, Cap3.c}]

theorem compute_verification_instances :
    findCounterexampleWeight cap3Elems L_nonhered_SE_list = none ∧
    ∃ w : Cap3 → ℚ,
      findCounterexampleWeight cap3Elems L_bottleneck_not_sum_list = some w ∧
      ¬ GreedyOptimalFor L_bottleneck_not_sum w := by
  have helems : ∀ u : Cap3, u ∈ cap3Elems := by intro u; cases u <;> simp [cap3Elems]
  have h1eq : L_nonhered_SE_list.toFinset = L_nonhered_SE := by decide
  have h2eq : L_bottleneck_not_sum_list.toFinset = L_bottleneck_not_sum := by decide
  have hpass : findCounterexampleWeight cap3Elems L_nonhered_SE_list = none := by
    rw [findCounterexampleWeight_eq_none_iff_strongExchange helems, h1eq]
    exact L_nonhered_SE_props.2.2.2.1
  refine ⟨hpass, ?_⟩
  cases hres : findCounterexampleWeight cap3Elems L_bottleneck_not_sum_list with
  | none =>
    have hse := (findCounterexampleWeight_eq_none_iff_strongExchange helems _).mp hres
    rw [h2eq] at hse
    exact absurd hse countermodel_bottleneck_not_sum.2.2.2.2.2.1
  | some w =>
    refine ⟨w, rfl, ?_⟩
    have hfail := findCounterexampleWeight_counterexample helems
      (h2eq ▸ countermodel_bottleneck_not_sum.1)
      (h2eq ▸ countermodel_bottleneck_not_sum.2.1) hres
    rwa [h2eq] at hfail

end ConcreteInstancesAndCountermodels

end GreedyAcquisition

#print axioms GreedyAcquisition.hereditary_greedyOptimal_iff_matroidExchange
#print axioms GreedyAcquisition.accessible_greedyOptimal_iff_strongExchange
#print axioms GreedyAcquisition.accessible_greedyOptimalNonneg_iff_strongExchange
#print axioms GreedyAcquisition.accessible_greedyOptimal01_iff_greedyOptimal
#print axioms GreedyAcquisition.accessible_greedyBottleneckOptimal_iff_bottleneckAugmentation
#print axioms GreedyAcquisition.accessible_greedyBottleneckOptimalNonneg_iff_bottleneckAugmentation
#print axioms GreedyAcquisition.accessible_greedyBottleneckOptimal01_iff_bottleneckAugmentation
#print axioms GreedyAcquisition.bottleneckAugmentation_equal_card
#print axioms GreedyAcquisition.strongExchange_imp_bottleneckAugmentation
#print axioms GreedyAcquisition.hereditary_bottleneckAugmentation_iff_matroidExchange
#print axioms GreedyAcquisition.greedyRemovalOptimal_iff_obstructionElimination
#print axioms GreedyAcquisition.greedyRemovalOptimal_upwardClosed_iff
#print axioms GreedyAcquisition.greedy_approx_ratio_bound
#print axioms GreedyAcquisition.not_bottleneckAugmentation_unbounded_ratio
#print axioms GreedyAcquisition.findCounterexampleWeight_eq_none_iff_strongExchange
#print axioms GreedyAcquisition.findCounterexampleWeight_sound
#print axioms GreedyAcquisition.findCounterexampleWeight_counterexample
#print axioms GreedyAcquisition.countermodel_bottleneck_not_sum
#print axioms GreedyAcquisition.countermodel_prerequisite_order_fails
#print axioms GreedyAcquisition.L_nongreedoid_SE_props
#print axioms GreedyAcquisition.degenerate_inacc_opt_not_SE
#print axioms GreedyAcquisition.compute_verification_instances