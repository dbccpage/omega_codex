import Mathlib

/-!
# 010 — Nonmonotone repair acquisition

Exact obstruction certification and counterexample-guided minimum-cost
acquisition for arbitrary (nonmonotone) finite capability feasibility
predicates `F : Finset U → Prop`:
1. Signed partial configurations `(P, N)` with `Disjoint P N`, extensions,
   and obstruction certificates (handling empty universe, universally feasible,
   universally infeasible, and zero-cost degenerate cases).
2. Existence of obstruction certificates and minimal signed obstruction
   certificates for every infeasible configuration, plus exact feasibility
   characterization.
3. Exact disjunctive Boolean clause (CNF) representation from signed
   obstructions (constructive equivalence via decidable membership).
4. Exact characterization of when positive literals alone suffice
   (`UpwardClosed F`) or negative literals alone suffice (`DownwardClosed F`),
   recovering ordinary monotone hitting-set acquisition as an exact
   specialization.
5. Effective 2-phase minimal-obstruction shrinking algorithm and constructive
   signed CEGIS minimum-cost acquisition algorithm with proved soundness,
   strict progress, termination, infeasibility refusal, and global optimality
   under explicit finite oracle assumptions (without claiming efficient
   polynomial-time synthesis).
6. Exact completion-count formula `2^(|U| - |P| - |N|)`, exponential separation
   (`2^n` vs. `1` certificate) between full-configuration exclusion and partial
   obstruction certificates, and nonmonotone countermodels defeating positive
   hitting constraints and pure-sign clauses.
-/

namespace NonmonotoneAcquisition

universe u

/-! ## Section 1: Signed partial configurations, extensions, and obstructions -/

/-- A signed partial capability configuration `(pos, neg)` with disjoint required-present
    capabilities `pos` and required-absent capabilities `neg`. -/
structure SignedPartial (U : Type u) where
  pos : Finset U
  neg : Finset U
  disjoint : Disjoint pos neg

theorem SignedPartial.ext {U : Type u} {c₁ c₂ : SignedPartial U}
    (hp : c₁.pos = c₂.pos) (hn : c₁.neg = c₂.neg) : c₁ = c₂ := by
  cases c₁; cases c₂
  cases hp; cases hn
  rfl

/-- Number of fixed (signed) capabilities in a partial configuration. -/
def SignedPartial.size {U : Type u} (c : SignedPartial U) : ℕ :=
  c.pos.card + c.neg.card

/-- The empty partial configuration (imposes no requirements). -/
def SignedPartial.empty (U : Type u) : SignedPartial U where
  pos := ∅
  neg := ∅
  disjoint := Finset.disjoint_left.mpr fun _ h => by simp at h

theorem SignedPartial.pos_inter_neg_eq_empty {U : Type u} [DecidableEq U]
    (c : SignedPartial U) : c.pos ∩ c.neg = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp c.disjoint

/-- Complete configuration `B` extends signed partial configuration `(P, N)` iff
    `P ⊆ B` and `B ∩ N = ∅` (expressed via `Disjoint B c.neg`). -/
def Extends {U : Type u} (B : Finset U) (c : SignedPartial U) : Prop :=
  c.pos ⊆ B ∧ Disjoint B c.neg

theorem extends_iff_inter_empty {U : Type u} [DecidableEq U]
    (B : Finset U) (c : SignedPartial U) :
    Extends B c ↔ c.pos ⊆ B ∧ B ∩ c.neg = ∅ := by
  unfold Extends
  rw [Finset.disjoint_iff_inter_eq_empty]

instance instDecidableExtends {U : Type u} [DecidableEq U]
    (B : Finset U) (c : SignedPartial U) : Decidable (Extends B c) := by
  unfold Extends
  rw [Finset.disjoint_iff_inter_eq_empty]
  infer_instance

/-- Weakening / sub-configuration order: `c₁` imposes a subset of `c₂`'s constraints. -/
def SubPartial {U : Type u} (c₁ c₂ : SignedPartial U) : Prop :=
  c₁.pos ⊆ c₂.pos ∧ c₁.neg ⊆ c₂.neg

theorem subPartial_refl {U : Type u} (c : SignedPartial U) : SubPartial c c :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem subPartial_trans {U : Type u} {c₁ c₂ c₃ : SignedPartial U}
    (h12 : SubPartial c₁ c₂) (h23 : SubPartial c₂ c₃) : SubPartial c₁ c₃ :=
  ⟨Finset.Subset.trans h12.1 h23.1, Finset.Subset.trans h12.2 h23.2⟩

theorem subPartial_antisymm {U : Type u} {c₁ c₂ : SignedPartial U}
    (h12 : SubPartial c₁ c₂) (h21 : SubPartial c₂ c₁) : c₁ = c₂ :=
  SignedPartial.ext (Finset.Subset.antisymm h12.1 h21.1) (Finset.Subset.antisymm h12.2 h21.2)

theorem extends_of_subPartial {U : Type u} {B : Finset U} {c₁ c₂ : SignedPartial U}
    (hsub : SubPartial c₁ c₂) (hext : Extends B c₂) : Extends B c₁ :=
  ⟨Finset.Subset.trans hsub.1 hext.1,
   Finset.disjoint_left.mpr fun x hxB hx1 => Finset.disjoint_left.mp hext.2 hxB (hsub.2 hx1)⟩

theorem self_extends_pos {U : Type u} (c : SignedPartial U) : Extends c.pos c :=
  ⟨Finset.Subset.refl _, c.disjoint⟩

theorem extends_empty {U : Type u} (B : Finset U) : Extends B (SignedPartial.empty U) :=
  ⟨Finset.empty_subset _, Finset.disjoint_left.mpr fun _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem size_lt_of_strict_subPartial {U : Type u} {c₁ c₂ : SignedPartial U}
    (hsub : SubPartial c₁ c₂) (hne : c₁ ≠ c₂) :
    c₁.size < c₂.size := by
  have hp : c₁.pos.card ≤ c₂.pos.card := Finset.card_le_card hsub.1
  have hn : c₁.neg.card ≤ c₂.neg.card := Finset.card_le_card hsub.2
  unfold SignedPartial.size
  by_cases hpeq : c₁.pos = c₂.pos
  · have hnneq : c₁.neg ≠ c₂.neg := fun hneq => hne (SignedPartial.ext hpeq hneq)
    have hss : c₁.neg ⊂ c₂.neg := Finset.ssubset_iff_subset_ne.mpr ⟨hsub.2, hnneq⟩
    have hlt := Finset.card_lt_card hss
    omega
  · have hss : c₁.pos ⊂ c₂.pos := Finset.ssubset_iff_subset_ne.mpr ⟨hsub.1, hpeq⟩
    have hlt := Finset.card_lt_card hss
    omega

/-- Full-configuration signed partial encoding of a complete configuration `B`. -/
def ofComplete {U : Type u} [Fintype U] [DecidableEq U] (B : Finset U) : SignedPartial U where
  pos := B
  neg := Finset.univ \ B
  disjoint := Finset.disjoint_left.mpr fun _ hxB hdiff => (Finset.mem_sdiff.mp hdiff).2 hxB

theorem extends_ofComplete_iff {U : Type u} [Fintype U] [DecidableEq U]
    (B' B : Finset U) :
    Extends B' (ofComplete B) ↔ B' = B := by
  constructor
  · rintro ⟨hsub, hdisj⟩
    apply Finset.Subset.antisymm _ hsub
    intro x hxB'
    by_cases hxB : x ∈ B
    · exact hxB
    · exfalso
      exact Finset.disjoint_left.mp hdisj hxB' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩)
  · rintro rfl
    exact ⟨Finset.Subset.refl _, (ofComplete _).disjoint⟩

theorem ofComplete_size {U : Type u} [Fintype U] [DecidableEq U] (B : Finset U) :
    (ofComplete B).size = Fintype.card U := by
  have hunion : B ∪ (Finset.univ \ B) = Finset.univ := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  have h := Finset.card_union_of_disjoint (ofComplete B).disjoint
  change (B ∪ (Finset.univ \ B)).card = B.card + (Finset.univ \ B).card at h
  rw [hunion, Finset.card_univ] at h
  exact h.symm

/-- A signed obstruction certificate is a partial configuration having no feasible completion. -/
def IsObstruction {U : Type u} (F : Finset U → Prop) (c : SignedPartial U) : Prop :=
  ∀ B : Finset U, Extends B c → ¬ F B

/-- Inclusion-minimal signed obstruction certificate. -/
def IsMinimalObstruction {U : Type u} (F : Finset U → Prop) (c : SignedPartial U) : Prop :=
  IsObstruction F c ∧
    ∀ c' : SignedPartial U, SubPartial c' c → IsObstruction F c' → c' = c

theorem isObstruction_of_subPartial {U : Type u} {F : Finset U → Prop}
    {c₁ c₂ : SignedPartial U} (hsub : SubPartial c₁ c₂) (h1 : IsObstruction F c₁) :
    IsObstruction F c₂ :=
  fun B hB => h1 B (extends_of_subPartial hsub hB)

/-- Degenerate case: universal infeasibility is certified by the empty partial configuration. -/
theorem empty_isMinimalObstruction_of_all_infeasible {U : Type u} {F : Finset U → Prop}
    (hnone : ∀ B : Finset U, ¬ F B) :
    IsMinimalObstruction F (SignedPartial.empty U) := by
  refine ⟨fun B _ => hnone B, fun c' hsub _ => ?_⟩
  exact SignedPartial.ext (Finset.subset_empty.mp hsub.1) (Finset.subset_empty.mp hsub.2)

/-- Degenerate case: universal feasibility admits no obstruction certificate at all. -/
theorem no_obstruction_of_all_feasible {U : Type u} {F : Finset U → Prop}
    (hall : ∀ B : Finset U, F B) (c : SignedPartial U) :
    ¬ IsObstruction F c :=
  fun h => h c.pos (self_extends_pos c) (hall c.pos)

/-! ## Section 2: Existence, minimality, and feasibility characterization (Requirements 1, 2, 3) -/

/-- Requirement 1: Every infeasible complete configuration admits a signed obstruction
    certificate that it extends (100% constructive). -/
theorem infeasible_admits_obstruction {U : Type u} [Fintype U] [DecidableEq U]
    {F : Finset U → Prop} {B : Finset U} (hnot : ¬ F B) :
    Extends B (ofComplete B) ∧ IsObstruction F (ofComplete B) := by
  refine ⟨(extends_ofComplete_iff B B).mpr rfl, fun B' hB' => ?_⟩
  rw [(extends_ofComplete_iff B' B).mp hB']
  exact hnot

private theorem exists_minimal_obstruction_below_aux {U : Type u} {F : Finset U → Prop} :
    ∀ (n : ℕ) (c : SignedPartial U), c.size ≤ n → IsObstruction F c →
      ∃ m : SignedPartial U, SubPartial m c ∧ IsMinimalObstruction F m
  | 0, c, h0, hc => by
      refine ⟨c, subPartial_refl c, hc, fun c' hsub _ => ?_⟩
      have hp0 : c.pos.card = 0 := by unfold SignedPartial.size at h0; omega
      have hn0 : c.neg.card = 0 := by unfold SignedPartial.size at h0; omega
      have hp : c.pos = ∅ := Finset.card_eq_zero.mp hp0
      have hn : c.neg = ∅ := Finset.card_eq_zero.mp hn0
      unfold SubPartial at hsub
      rw [hp, hn] at hsub
      exact SignedPartial.ext
        ((Finset.subset_empty.mp hsub.1).trans hp.symm)
        ((Finset.subset_empty.mp hsub.2).trans hn.symm)
  | n + 1, c, hle, hc => by
      rcases Classical.em (∀ c' : SignedPartial U, SubPartial c' c → IsObstruction F c' → c' = c)
        with hmin | hnmin
      · exact ⟨c, subPartial_refl c, hc, hmin⟩
      · obtain ⟨c', hc'⟩ := Classical.not_forall.mp hnmin
        obtain ⟨hsub, hc'2⟩ := Classical.not_imp.mp hc'
        obtain ⟨hc'obs, hne⟩ := Classical.not_imp.mp hc'2
        have hlt := size_lt_of_strict_subPartial hsub hne
        obtain ⟨m, hmc', hm_min⟩ := exists_minimal_obstruction_below_aux n c' (by omega) hc'obs
        exact ⟨m, subPartial_trans hmc' hsub, hm_min⟩

/-- Every obstruction certificate contains a minimal signed obstruction certificate
    (classical existence for arbitrary undecidable `F`; constructive shrinking for
    decidable `F` is supplied in Section 5). -/
theorem exists_minimal_obstruction_below {U : Type u} {F : Finset U → Prop}
    {c : SignedPartial U} (hc : IsObstruction F c) :
    ∃ m : SignedPartial U, SubPartial m c ∧ IsMinimalObstruction F m :=
  exists_minimal_obstruction_below_aux c.size c le_rfl hc

/-- Requirement 2: Every infeasible complete configuration extends a minimal signed
    obstruction certificate. -/
theorem infeasible_admits_minimal_obstruction {U : Type u} [Fintype U] [DecidableEq U]
    {F : Finset U → Prop} {B : Finset U} (hnot : ¬ F B) :
    ∃ m : SignedPartial U, Extends B m ∧ IsMinimalObstruction F m := by
  obtain ⟨hext, hobs⟩ := infeasible_admits_obstruction hnot
  obtain ⟨m, hsub, hmin⟩ := exists_minimal_obstruction_below hobs
  exact ⟨m, extends_of_subPartial hsub hext, hmin⟩

/-- Requirement 3: A complete configuration `B` is feasible iff it violates (does not
    extend) every minimal signed obstruction certificate. -/
theorem feasible_iff_no_minimal_obstruction {U : Type u} [Fintype U] [DecidableEq U]
    (F : Finset U → Prop) (B : Finset U) :
    F B ↔ ∀ m : SignedPartial U, IsMinimalObstruction F m → ¬ Extends B m := by
  constructor
  · intro hFB m hm hB
    exact hm.1 B hB hFB
  · intro hno
    exact Classical.byContradiction fun hnot => by
      obtain ⟨m, hmB, hm_min⟩ := infeasible_admits_minimal_obstruction hnot
      exact hno m hm_min hmB

/-- Single-element erase criterion for minimality of an obstruction certificate. -/
def erasePos {U : Type u} [DecidableEq U] (c : SignedPartial U) (x : U) : SignedPartial U where
  pos := c.pos.erase x
  neg := c.neg
  disjoint := Finset.disjoint_left.mpr fun y hy =>
    Finset.disjoint_left.mp c.disjoint (Finset.mem_erase.mp hy).2

def eraseNeg {U : Type u} [DecidableEq U] (c : SignedPartial U) (x : U) : SignedPartial U where
  pos := c.pos
  neg := c.neg.erase x
  disjoint := Finset.disjoint_left.mpr fun y hy hyn =>
    Finset.disjoint_left.mp c.disjoint hy (Finset.mem_erase.mp hyn).2

theorem isMinimalObstruction_iff_no_single_erase {U : Type u} [DecidableEq U]
    (F : Finset U → Prop) (c : SignedPartial U) :
    IsMinimalObstruction F c ↔
      IsObstruction F c ∧
      (∀ x ∈ c.pos, ¬ IsObstruction F (erasePos c x)) ∧
      (∀ x ∈ c.neg, ¬ IsObstruction F (eraseNeg c x)) := by
  constructor
  · rintro ⟨hc, hmin⟩
    refine ⟨hc, ?_, ?_⟩
    · intro x hx hobs
      have hsub : SubPartial (erasePos c x) c := ⟨Finset.erase_subset x c.pos, Finset.Subset.refl _⟩
      have heq := hmin (erasePos c x) hsub hobs
      have hxp : x ∈ (erasePos c x).pos := by rw [heq]; exact hx
      exact (Finset.mem_erase.mp hxp).1 rfl
    · intro x hx hobs
      have hsub : SubPartial (eraseNeg c x) c := ⟨Finset.Subset.refl _, Finset.erase_subset x c.neg⟩
      have heq := hmin (eraseNeg c x) hsub hobs
      have hxn : x ∈ (eraseNeg c x).neg := by rw [heq]; exact hx
      exact (Finset.mem_erase.mp hxn).1 rfl
  · rintro ⟨hc, hpos, hneg⟩
    refine ⟨hc, fun c' hsub hc' => ?_⟩
    by_contra hne
    by_cases hpeq : c'.pos = c.pos
    · have hnneq : c'.neg ≠ c.neg := fun h => hne (SignedPartial.ext hpeq h)
      have hnot_sub : ¬ c.neg ⊆ c'.neg := fun h => hnneq (Finset.Subset.antisymm hsub.2 h)
      obtain ⟨x, hxc, hxnot⟩ := Finset.not_subset.mp hnot_sub
      have hsub_e : SubPartial c' (eraseNeg c x) :=
        ⟨hsub.1, fun y hy => Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ hy), hsub.2 hy⟩⟩
      exact hneg x hxc (isObstruction_of_subPartial hsub_e hc')
    · have hnot_sub : ¬ c.pos ⊆ c'.pos := fun h => hpeq (Finset.Subset.antisymm hsub.1 h)
      obtain ⟨x, hxc, hxnot⟩ := Finset.not_subset.mp hnot_sub
      have hsub_e : SubPartial c' (erasePos c x) :=
        ⟨fun y hy => Finset.mem_erase.mpr ⟨fun h => hxnot (h ▸ hy), hsub.1 hy⟩, hsub.2⟩
      exact hpos x hxc (isObstruction_of_subPartial hsub_e hc')

/-! ## Section 3: Exact Boolean clause (CNF) representation (Requirement 4) -/

/-- A signed Boolean literal over universe `U`. -/
inductive SignedLiteral (U : Type u) where
  | pos (x : U) : SignedLiteral U
  | neg (x : U) : SignedLiteral U
deriving DecidableEq

/-- Truth of a signed literal at configuration `B : Finset U`. -/
def evalLiteral {U : Type u} (B : Finset U) : SignedLiteral U → Prop
  | .pos x => x ∈ B
  | .neg x => x ∉ B

/-- Satisfaction of a disjunctive clause (list of literals). -/
def evalClause {U : Type u} (B : Finset U) (cl : List (SignedLiteral U)) : Prop :=
  ∃ l ∈ cl, evalLiteral B l

/-- The blocking Boolean clause induced by a signed partial configuration `c = (P, N)`:
    `(⋁_{x ∈ P} ¬x) ∨ (⋁_{x ∈ N} x)`. Note the exact sign duality: required-present
    elements in `c.pos` become negative literals and `c.neg` become positive literals. -/
def SatisfiesBlockingClause {U : Type u} (B : Finset U) (c : SignedPartial U) : Prop :=
  (∃ x ∈ c.pos, x ∉ B) ∨ (∃ x ∈ c.neg, x ∈ B)

/-- Explicit list-of-literals construction of a blocking clause from enumerated lists of `P` and `N`. -/
def blockingClauseList {U : Type u} (ps ns : List U) : List (SignedLiteral U) :=
  ps.map SignedLiteral.neg ++ ns.map SignedLiteral.pos

theorem evalClause_blockingClauseList {U : Type u} (B : Finset U)
    (c : SignedPartial U) (ps ns : List U)
    (hps : ∀ x, x ∈ ps ↔ x ∈ c.pos) (hns : ∀ x, x ∈ ns ↔ x ∈ c.neg) :
    evalClause B (blockingClauseList ps ns) ↔ SatisfiesBlockingClause B c := by
  unfold evalClause blockingClauseList SatisfiesBlockingClause
  constructor
  · rintro ⟨l, hl, hev⟩
    rcases List.mem_append.mp hl with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, rfl⟩
      exact Or.inl ⟨x, (hps x).mp hx, hev⟩
    · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
      exact Or.inr ⟨x, (hns x).mp hx, hev⟩
  · rintro (⟨x, hx, hnotB⟩ | ⟨x, hx, hxB⟩)
    · exact ⟨SignedLiteral.neg x, List.mem_append_left _ (List.mem_map.mpr ⟨x, (hps x).mpr hx, rfl⟩), hnotB⟩
    · exact ⟨SignedLiteral.pos x, List.mem_append_right _ (List.mem_map.mpr ⟨x, (hns x).mpr hx, rfl⟩), hxB⟩

/-- Requirement 4a (100% constructive): satisfying the blocking clause of `c` is equivalent
    to NOT extending `c`. -/
theorem satisfiesBlockingClause_iff_not_extends {U : Type u} [DecidableEq U]
    (B : Finset U) (c : SignedPartial U) :
    SatisfiesBlockingClause B c ↔ ¬ Extends B c := by
  constructor
  · rintro (⟨x, hxp, hxnotB⟩ | ⟨x, hxn, hxB⟩) ⟨hsub, hdisj⟩
    · exact hxnotB (hsub hxp)
    · exact Finset.disjoint_left.mp hdisj hxB hxn
  · intro hnot
    by_cases hsub : c.pos ⊆ B
    · right
      have hndisj : ¬ Disjoint B c.neg := fun hd => hnot ⟨hsub, hd⟩
      have hnotall : ¬ ∀ x ∈ c.neg, x ∉ B := fun hall =>
        hndisj (Finset.disjoint_left.mpr fun x hxB hxn => hall x hxn hxB)
      have hex : ∃ x ∈ c.neg, x ∈ B := by
        by_contra hno
        apply hnotall
        intro x hxn hxB
        exact hno ⟨x, hxn, hxB⟩
      exact hex
    · left
      obtain ⟨x, hxp, hxnotB⟩ := Finset.not_subset.mp hsub
      exact ⟨x, hxp, hxnotB⟩

/-- Requirement 4b (Exact prime-implicate CNF theorem): `F B` holds iff `B` satisfies
    the blocking clause of every minimal signed obstruction certificate. -/
theorem feasible_iff_all_minimal_clauses {U : Type u} [Fintype U] [DecidableEq U]
    (F : Finset U → Prop) (B : Finset U) :
    F B ↔ ∀ m : SignedPartial U, IsMinimalObstruction F m → SatisfiesBlockingClause B m := by
  rw [feasible_iff_no_minimal_obstruction F B]
  exact forall_congr' fun m => imp_congr_right fun _ => (satisfiesBlockingClause_iff_not_extends B m).symm

/-! ## Section 4: Pure-sign clauses and exact monotone hitting-set specialization (Requirements 5 and 6) -/

/-- Upward closure (monotonicity) of a feasibility predicate. -/
def UpwardClosed {U : Type u} (F : Finset U → Prop) : Prop :=
  ∀ B B' : Finset U, B ⊆ B' → F B → F B'

/-- Downward closure (anti-monotonicity / independence system) of a feasibility predicate. -/
def DownwardClosed {U : Type u} (F : Finset U → Prop) : Prop :=
  ∀ B B' : Finset U, B' ⊆ B → F B → F B'

/-- A pure negative partial configuration `(∅, H)` produces a pure POSITIVE hitting clause `B ∩ H ≠ ∅`. -/
def pureNegPartial {U : Type u} (H : Finset U) : SignedPartial U where
  pos := ∅
  neg := H
  disjoint := Finset.disjoint_left.mpr fun _ h => by simp at h

/-- A pure positive partial configuration `(K, ∅)` produces a pure NEGATIVE forbidden-subset clause `¬(K ⊆ B)`. -/
def purePosPartial {U : Type u} (K : Finset U) : SignedPartial U where
  pos := K
  neg := ∅
  disjoint := Finset.disjoint_left.mpr fun _ _ h => by simp at h

theorem blockingClause_pureNeg_iff_hits {U : Type u} [DecidableEq U] (B H : Finset U) :
    SatisfiesBlockingClause B (pureNegPartial H) ↔ (B ∩ H).Nonempty := by
  unfold SatisfiesBlockingClause pureNegPartial
  constructor
  · rintro (⟨_, hx, _⟩ | ⟨x, hxH, hxB⟩)
    · simp at hx
    · exact ⟨x, Finset.mem_inter.mpr ⟨hxB, hxH⟩⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxH⟩
    exact Or.inr ⟨x, hxH, hxB⟩

theorem blockingClause_purePos_iff_not_subset {U : Type u} [DecidableEq U] (B K : Finset U) :
    SatisfiesBlockingClause B (purePosPartial K) ↔ ¬ K ⊆ B := by
  unfold SatisfiesBlockingClause purePosPartial
  constructor
  · rintro (⟨x, hxK, hxnotB⟩ | ⟨_, hx, _⟩)
    · intro hsub; exact hxnotB (hsub hxK)
    · simp at hx
  · intro hnot
    obtain ⟨x, hxK, hxnotB⟩ := Finset.not_subset.mp hnot
    exact Or.inl ⟨x, hxK, hxnotB⟩

/-- Requirement 5a (Positive literals alone): pure positive hitting-set clauses suffice
    to characterize `F` iff every minimal obstruction has `pos = ∅` iff `F` is upward-closed. -/
theorem positive_literals_suffice_iff_upwardClosed {U : Type u} [Fintype U] [DecidableEq U]
    (F : Finset U → Prop) :
    (UpwardClosed F ↔ ∀ m : SignedPartial U, IsMinimalObstruction F m → m.pos = ∅) ∧
    (UpwardClosed F ↔ ∃ ℋ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ H ∈ ℋ, (B ∩ H).Nonempty) := by
  have h12 : UpwardClosed F → ∀ m : SignedPartial U, IsMinimalObstruction F m → m.pos = ∅ := by
    intro hup m hm
    let m' : SignedPartial U := pureNegPartial m.neg
    have hsub : SubPartial m' m := ⟨Finset.empty_subset _, Finset.Subset.refl _⟩
    have hobs' : IsObstruction F m' := by
      intro B hB hFB
      have hB' : Extends (B ∪ m.pos) m := by
        refine ⟨Finset.subset_union_right, Finset.disjoint_left.mpr fun x hx hxn => ?_⟩
        rcases Finset.mem_union.mp hx with hxB | hxp
        · exact Finset.disjoint_left.mp hB.2 hxB hxn
        · exact Finset.disjoint_left.mp m.disjoint hxp hxn
      exact hm.1 (B ∪ m.pos) hB' (hup B (B ∪ m.pos) Finset.subset_union_left hFB)
    have heq := hm.2 m' hsub hobs'
    exact (congrArg SignedPartial.pos heq).symm
  have h23 : (∀ m : SignedPartial U, IsMinimalObstruction F m → m.pos = ∅) →
      ∃ ℋ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ H ∈ ℋ, (B ∩ H).Nonempty := by
    intro hpos0
    refine ⟨{H : Finset U | IsMinimalObstruction F (pureNegPartial H)}, fun B => ?_⟩
    rw [feasible_iff_all_minimal_clauses F B]
    constructor
    · intro hall H hH
      exact (blockingClause_pureNeg_iff_hits B H).mp (hall (pureNegPartial H) hH)
    · intro hhit m hm
      have hmeq : m = pureNegPartial m.neg := SignedPartial.ext (hpos0 m hm) rfl
      rw [hmeq, blockingClause_pureNeg_iff_hits]
      exact hhit m.neg (hmeq ▸ hm)
  have h31 : (∃ ℋ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ H ∈ ℋ, (B ∩ H).Nonempty) →
      UpwardClosed F := by
    rintro ⟨ℋ, hℋ⟩ B B' hBB' hFB
    rw [hℋ] at hFB ⊢
    intro H hH
    rcases hFB H hH with ⟨x, hx⟩
    rcases Finset.mem_inter.mp hx with ⟨hxB, hxH⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hBB' hxB, hxH⟩⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨fun h1 => h23 (h12 h1), h31⟩⟩

/-- Requirement 5b (Negative literals alone): pure negative forbidden-subset clauses suffice
    to characterize `F` iff every minimal obstruction has `neg = ∅` iff `F` is downward-closed. -/
theorem negative_literals_suffice_iff_downwardClosed {U : Type u} [Fintype U] [DecidableEq U]
    (F : Finset U → Prop) :
    (DownwardClosed F ↔ ∀ m : SignedPartial U, IsMinimalObstruction F m → m.neg = ∅) ∧
    (DownwardClosed F ↔ ∃ ℱ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ K ∈ ℱ, ¬ K ⊆ B) := by
  have h12 : DownwardClosed F → ∀ m : SignedPartial U, IsMinimalObstruction F m → m.neg = ∅ := by
    intro hdn m hm
    let m' : SignedPartial U := purePosPartial m.pos
    have hsub : SubPartial m' m := ⟨Finset.Subset.refl _, Finset.empty_subset _⟩
    have hobs' : IsObstruction F m' := by
      intro B hB hFB
      have hB' : Extends (B \ m.neg) m := by
        refine ⟨fun x hxp => Finset.mem_sdiff.mpr ⟨hB.1 hxp, Finset.disjoint_left.mp m.disjoint hxp⟩,
                Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp hx).2⟩
      exact hm.1 (B \ m.neg) hB' (hdn B (B \ m.neg) Finset.sdiff_subset hFB)
    have heq := hm.2 m' hsub hobs'
    exact (congrArg SignedPartial.neg heq).symm
  have h23 : (∀ m : SignedPartial U, IsMinimalObstruction F m → m.neg = ∅) →
      ∃ ℱ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ K ∈ ℱ, ¬ K ⊆ B := by
    intro hneg0
    refine ⟨{K : Finset U | IsMinimalObstruction F (purePosPartial K)}, fun B => ?_⟩
    rw [feasible_iff_all_minimal_clauses F B]
    constructor
    · intro hall K hK
      exact (blockingClause_purePos_iff_not_subset B K).mp (hall (purePosPartial K) hK)
    · intro hforb m hm
      have hmeq : m = purePosPartial m.pos := SignedPartial.ext rfl (hneg0 m hm)
      rw [hmeq, blockingClause_purePos_iff_not_subset]
      exact hforb m.pos (hmeq ▸ hm)
  have h31 : (∃ ℱ : Set (Finset U), ∀ B : Finset U, F B ↔ ∀ K ∈ ℱ, ¬ K ⊆ B) →
      DownwardClosed F := by
    rintro ⟨ℱ, hℱ⟩ B B' hB'B hFB
    rw [hℱ] at hFB ⊢
    intro K hK hKB'
    exact hFB K hK (Finset.Subset.trans hKB' hB'B)
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨fun h1 => h23 (h12 h1), h31⟩⟩

/-- Requirement 6 (Exact specialization to monotone hitting-set acquisition):
    when `F` is upward-closed, `(∅, H)` is an obstruction iff `¬ F (univ \ H)`,
    minimality is inclusion-minimal infeasible complement, and `F B` holds iff
    `B` hits every minimal monotone obstruction `H`. -/
theorem monotone_hitting_set_specialization {U : Type u} [Fintype U] [DecidableEq U]
    {F : Finset U → Prop} (hup : UpwardClosed F) :
    (∀ H : Finset U, IsObstruction F (pureNegPartial H) ↔ ¬ F (Finset.univ \ H)) ∧
    (∀ H : Finset U, IsMinimalObstruction F (pureNegPartial H) ↔
        ¬ F (Finset.univ \ H) ∧ ∀ H' : Finset U, H' ⊂ H → F (Finset.univ \ H')) ∧
    (∀ B : Finset U, F B ↔ ∀ H : Finset U, IsMinimalObstruction F (pureNegPartial H) →
        (B ∩ H).Nonempty) := by
  have hobs : ∀ H : Finset U, IsObstruction F (pureNegPartial H) ↔ ¬ F (Finset.univ \ H) := by
    intro H
    constructor
    · intro h
      exact h (Finset.univ \ H)
        ⟨Finset.empty_subset _, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2⟩
    · intro hnot B hB hFB
      have hsub : B ⊆ Finset.univ \ H := fun x hxB =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hB.2 hxB⟩
      exact hnot (hup B (Finset.univ \ H) hsub hFB)
  have hmin : ∀ H : Finset U, IsMinimalObstruction F (pureNegPartial H) ↔
      ¬ F (Finset.univ \ H) ∧ ∀ H' : Finset U, H' ⊂ H → F (Finset.univ \ H') := by
    intro H
    constructor
    · rintro ⟨ho, hm⟩
      refine ⟨(hobs H).mp ho, fun H' hss => Classical.byContradiction fun hnot => ?_⟩
      have heq := hm (pureNegPartial H') ⟨Finset.empty_subset _, hss.1⟩ ((hobs H').mpr hnot)
      exact hss.2 (show H' = H from congrArg SignedPartial.neg heq).ge
    · rintro ⟨hnot, hstrict⟩
      refine ⟨(hobs H).mpr hnot, fun c' hsub hc' => ?_⟩
      have hp' : c'.pos = ∅ := Finset.subset_empty.mp hsub.1
      have hceq : c' = pureNegPartial c'.neg := SignedPartial.ext hp' rfl
      rw [hceq] at hc' ⊢
      by_cases hne : c'.neg = H
      · exact SignedPartial.ext rfl hne
      · exfalso
        exact ((hobs c'.neg).mp hc') (hstrict c'.neg (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.2, hne⟩))
  have hfeas : ∀ B : Finset U, F B ↔
      ∀ H : Finset U, IsMinimalObstruction F (pureNegPartial H) → (B ∩ H).Nonempty := by
    have hpos0 := (positive_literals_suffice_iff_upwardClosed F).1.mp hup
    intro B
    rw [feasible_iff_all_minimal_clauses F B]
    constructor
    · intro hall H hH
      exact (blockingClause_pureNeg_iff_hits B H).mp (hall (pureNegPartial H) hH)
    · intro hhit m hm
      have hmeq : m = pureNegPartial m.neg := SignedPartial.ext (hpos0 m hm) rfl
      rw [hmeq, blockingClause_pureNeg_iff_hits]
      exact hhit m.neg (hmeq ▸ hm)
  exact ⟨hobs, hmin, hfeas⟩

/-! ## Section 5: Constructive signed CEGIS minimum-cost acquisition algorithm -/

section SignedCEGIS

variable {U : Type u} [DecidableEq U]

/-- Additive nonnegative integer cost of a capability configuration (zero costs allowed). -/
def configCost (cost : U → ℕ) (B : Finset U) : ℕ :=
  ∑ x ∈ B, cost x

/-- Minimum-cost feasible configuration specification. -/
def IsMinCostFeasible (F : Finset U → Prop) (cost : U → ℕ) (B : Finset U) : Prop :=
  F B ∧ ∀ B' : Finset U, F B' → configCost cost B ≤ configCost cost B'

/-- `B` avoids every signed obstruction in list `K`. -/
def AvoidsAll (B : Finset U) (K : List (SignedPartial U)) : Prop :=
  ∀ c ∈ K, ¬ Extends B c

instance instDecidableAvoidsAll (B : Finset U) (K : List (SignedPartial U)) :
    Decidable (AvoidsAll B K) := by
  unfold AvoidsAll
  infer_instance

/-- Computable enumeration of all subsets of a list `uList : List U`. -/
def allSubsets : List U → List (Finset U)
  | [] => [∅]
  | x :: xs =>
      let rest := allSubsets xs
      rest ++ rest.map (insert x)

theorem mem_allSubsets_of_complete {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (B : Finset U) : B ∈ allSubsets uList := by
  have haux : ∀ (L : List U) (S : Finset U), (∀ x ∈ S, x ∈ L) → S ∈ allSubsets L := by
    intro L
    induction L with
    | nil =>
      intro S hS
      have hSe : S = ∅ := by
        ext x
        exact ⟨fun hx => (List.not_mem_nil (hS x hx)).elim, fun hx => absurd hx (Finset.notMem_empty x)⟩
      rw [hSe]
      exact List.mem_singleton.mpr rfl
    | cons a as ih =>
      intro S hS
      simp only [allSubsets, List.mem_append, List.mem_map]
      by_cases ha : a ∈ S
      · right
        refine ⟨S.erase a, ih (S.erase a) fun x hx => ?_, Finset.insert_erase ha⟩
        rcases List.mem_cons.mp (hS x (Finset.mem_erase.mp hx).2) with rfl | htail
        · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
        · exact htail
      · left
        refine ih S fun x hx => ?_
        rcases List.mem_cons.mp (hS x hx) with rfl | htail
        · exact False.elim (ha hx)
        · exact htail
  exact haux uList B (fun x _ => hu x)

/-- Computable minimum-cost selector on a list of configurations. -/
def minCostOfList (cost : U → ℕ) : List (Finset U) → Option (Finset U)
  | [] => none
  | B :: rest =>
      match minCostOfList cost rest with
      | none => some B
      | some best => if configCost cost B ≤ configCost cost best then some B else some best

theorem minCostOfList_some_mem (cost : U → ℕ) :
    ∀ (L : List (Finset U)) (B : Finset U), minCostOfList cost L = some B → B ∈ L
  | [], _, h => (by first | cases h | exact absurd h (by simp))
  | A :: rest, B, h => by
      dsimp only [minCostOfList] at h
      cases hrec : minCostOfList cost rest with
      | none => rw [hrec] at h; cases h; exact List.mem_cons_self
      | some best =>
        rw [hrec] at h
        by_cases hle : configCost cost A ≤ configCost cost best
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]; exact List.mem_cons_self
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]; exact List.mem_cons_of_mem A (minCostOfList_some_mem cost rest best hrec)

theorem minCostOfList_some_le (cost : U → ℕ) :
    ∀ (L : List (Finset U)) (B : Finset U),
      minCostOfList cost L = some B → ∀ B' ∈ L, configCost cost B ≤ configCost cost B'
  | [], _, h => (by first | cases h | exact absurd h (by simp))
  | A :: rest, B, h => by
      dsimp only [minCostOfList] at h
      cases hrec : minCostOfList cost rest with
      | none =>
        rw [hrec] at h; cases h
        intro B' hB'
        rcases List.mem_cons.mp hB' with rfl | htail
        · exact le_rfl
        · have hnil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons C cs =>
              dsimp only [minCostOfList] at hrec
              cases h2 : minCostOfList cost cs <;> rw [h2] at hrec
              · exact (by first | cases hrec | exact absurd hrec (by simp))
              · (try dsimp only at hrec); split_ifs at hrec <;> exact (by first | cases hrec | exact absurd hrec (by simp))
          rw [hnil] at htail; cases htail
      | some best =>
        rw [hrec] at h
        have ih := minCostOfList_some_le cost rest best hrec
        by_cases hle : configCost cost A ≤ configCost cost best
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          intro B' hB'
          rcases List.mem_cons.mp hB' with rfl | htail
          · exact le_rfl
          · exact Nat.le_trans hle (ih B' htail)
        · simp only [hle, ↓reduceIte, Option.some.injEq] at h
          rw [← h]
          intro B' hB'
          rcases List.mem_cons.mp hB' with rfl | htail
          · omega
          · exact ih B' htail

theorem minCostOfList_eq_none_iff (cost : U → ℕ) :
    ∀ (L : List (Finset U)), minCostOfList cost L = none ↔ L = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | A :: rest => by
      constructor
      · intro h
        dsimp only [minCostOfList] at h
        cases hrec : minCostOfList cost rest with
        | none => rw [hrec] at h; exact (by first | cases h | exact absurd h (by simp))
        | some best =>
          rw [hrec] at h
          (try dsimp only at h); split_ifs at h <;> exact (by first | cases h | exact absurd h (by simp))
      · intro h; exact (by first | cases h | exact absurd h (by simp))

/-- Computable minimum-cost candidate avoiding all signed obstructions in `K`.
    Note: finite enumeration establishes exactness, not polynomial-time synthesis. -/
def minCostAvoiding (uList : List U) (cost : U → ℕ) (K : List (SignedPartial U)) :
    Option (Finset U) :=
  minCostOfList cost ((allSubsets uList).filter (fun B => decide (AvoidsAll B K)))

theorem minCostAvoiding_some_spec {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (cost : U → ℕ) (K : List (SignedPartial U)) {B : Finset U}
    (h : minCostAvoiding uList cost K = some B) :
    AvoidsAll B K ∧ ∀ B' : Finset U, AvoidsAll B' K → configCost cost B ≤ configCost cost B' := by
  have hmem := minCostOfList_some_mem cost _ B h
  rw [List.mem_filter] at hmem
  refine ⟨of_decide_eq_true hmem.2, fun B' hB' => ?_⟩
  have hB'mem : B' ∈ (allSubsets uList).filter (fun S => decide (AvoidsAll S K)) :=
    List.mem_filter.mpr ⟨mem_allSubsets_of_complete hu B', decide_eq_true hB'⟩
  exact minCostOfList_some_le cost _ B h B' hB'mem

theorem minCostAvoiding_none_spec {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (cost : U → ℕ) (K : List (SignedPartial U))
    (h : minCostAvoiding uList cost K = none) :
    ∀ B : Finset U, ¬ AvoidsAll B K := by
  have hnil := (minCostOfList_eq_none_iff cost _).mp h
  intro B hB
  have hmem : B ∈ (allSubsets uList).filter (fun S => decide (AvoidsAll S K)) :=
    List.mem_filter.mpr ⟨mem_allSubsets_of_complete hu B, decide_eq_true hB⟩
  rw [hnil] at hmem
  cases hmem

/-- Explicit finite obstruction-certificate oracle interface:
    on any infeasible configuration `B`, returns a valid signed obstruction extended by `B`. -/
structure ObstructionOracle (U : Type u) (F : Finset U → Prop) where
  certify : (B : Finset U) → ¬ F B → SignedPartial U
  certify_extends : ∀ (B : Finset U) (h : ¬ F B), Extends B (certify B h)
  certify_obstr : ∀ (B : Finset U) (h : ¬ F B), IsObstruction F (certify B h)

/-- Full-configuration exclusion oracle: blocks only the failed configuration `B` itself. -/
def fullExclusionOracle [Fintype U] (F : Finset U → Prop) : ObstructionOracle U F where
  certify B _ := ofComplete B
  certify_extends B _ := (extends_ofComplete_iff B B).mpr rfl
  certify_obstr B h := (infeasible_admits_obstruction h).2

/-- Decidable check for `IsObstruction F c` over a complete universe list `uList`. -/
def isObsBool (uList : List U) (F : Finset U → Prop) [DecidablePred F]
    (c : SignedPartial U) : Bool :=
  (allSubsets uList).all (fun B => !decide (Extends B c) || !decide (F B))

theorem isObsBool_eq_true_iff {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F] (c : SignedPartial U) :
    isObsBool uList F c = true ↔ IsObstruction F c := by
  unfold isObsBool IsObstruction
  rw [List.all_eq_true]
  constructor
  · intro hall B hB hFB
    have h := hall B (mem_allSubsets_of_complete hu B)
    simp [hB, hFB] at h
  · intro hobs B _
    by_cases hB : Extends B c
    · have hnot : ¬ F B := hobs B hB
      simp [hB, hnot]
    · simp [hB]

/-- Constructive 2-phase minimal-obstruction shrinking:
    greedily drops elements from `pos`, then from `neg` (at most `2 * uList.length` checks).
    Monotonicity of `IsObstruction` guarantees the result is globally minimal after one pass. -/
def shrinkPos (uList : List U) (F : Finset U → Prop) [DecidablePred F] :
    List U → SignedPartial U → SignedPartial U
  | [], c => c
  | x :: xs, c =>
      let c' := erasePos c x
      if isObsBool uList F c' then shrinkPos uList F xs c' else shrinkPos uList F xs c

def shrinkNeg (uList : List U) (F : Finset U → Prop) [DecidablePred F] :
    List U → SignedPartial U → SignedPartial U
  | [], c => c
  | x :: xs, c =>
      let c' := eraseNeg c x
      if isObsBool uList F c' then shrinkNeg uList F xs c' else shrinkNeg uList F xs c

def shrinkObstruction (uList : List U) (F : Finset U → Prop) [DecidablePred F]
    (c : SignedPartial U) : SignedPartial U :=
  shrinkNeg uList F uList (shrinkPos uList F uList c)

private theorem shrinkPos_spec {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F] :
    ∀ (L : List U) (c : SignedPartial U),
      IsObstruction F c →
      let m := shrinkPos uList F L c
      SubPartial m c ∧ m.neg = c.neg ∧ IsObstruction F m ∧
        ∀ x ∈ L, x ∈ m.pos → ¬ IsObstruction F (erasePos m x)
  | [], c, hc => ⟨subPartial_refl c, rfl, hc, fun _ h => by cases h⟩
  | a :: xs, c, hc => by
      dsimp only [shrinkPos]
      by_cases hcan : isObsBool uList F (erasePos c a) = true
      · simp only [hcan, ↓reduceIte]
        have hc' : IsObstruction F (erasePos c a) := (isObsBool_eq_true_iff hu F _).mp hcan
        obtain ⟨hsub, hneg, hobs, hmin⟩ := shrinkPos_spec hu F xs (erasePos c a) hc'
        refine ⟨subPartial_trans hsub ⟨Finset.erase_subset a c.pos, Finset.Subset.refl _⟩,
          hneg, hobs, fun x hx hxm => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · exact False.elim ((Finset.mem_erase.mp (hsub.1 hxm)).1 rfl)
        · exact hmin x htail hxm
      · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
        have hnot_obs : ¬ IsObstruction F (erasePos c a) := fun h =>
          hcan ((isObsBool_eq_true_iff hu F _).mpr h)
        obtain ⟨hsub, hneg, hobs, hmin⟩ := shrinkPos_spec hu F xs c hc
        refine ⟨hsub, hneg, hobs, fun x hx hxm => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · intro hobs_m
          have hsub_e : SubPartial (erasePos (shrinkPos uList F xs c) x) (erasePos c x) :=
            ⟨Finset.erase_subset_erase x hsub.1, hsub.2⟩
          exact hnot_obs (isObstruction_of_subPartial hsub_e hobs_m)
        · exact hmin x htail hxm

private theorem shrinkNeg_spec {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F] :
    ∀ (L : List U) (c : SignedPartial U),
      IsObstruction F c →
      let m := shrinkNeg uList F L c
      SubPartial m c ∧ m.pos = c.pos ∧ IsObstruction F m ∧
        ∀ x ∈ L, x ∈ m.neg → ¬ IsObstruction F (eraseNeg m x)
  | [], c, hc => ⟨subPartial_refl c, rfl, hc, fun _ h => by cases h⟩
  | a :: xs, c, hc => by
      dsimp only [shrinkNeg]
      by_cases hcan : isObsBool uList F (eraseNeg c a) = true
      · simp only [hcan, ↓reduceIte]
        have hc' : IsObstruction F (eraseNeg c a) := (isObsBool_eq_true_iff hu F _).mp hcan
        obtain ⟨hsub, hpos, hobs, hmin⟩ := shrinkNeg_spec hu F xs (eraseNeg c a) hc'
        refine ⟨subPartial_trans hsub ⟨Finset.Subset.refl _, Finset.erase_subset a c.neg⟩,
          hpos, hobs, fun x hx hxm => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · exact False.elim ((Finset.mem_erase.mp (hsub.2 hxm)).1 rfl)
        · exact hmin x htail hxm
      · simp only [hcan, Bool.false_eq_true, ↓reduceIte]
        have hnot_obs : ¬ IsObstruction F (eraseNeg c a) := fun h =>
          hcan ((isObsBool_eq_true_iff hu F _).mpr h)
        obtain ⟨hsub, hpos, hobs, hmin⟩ := shrinkNeg_spec hu F xs c hc
        refine ⟨hsub, hpos, hobs, fun x hx hxm => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · intro hobs_m
          have hsub_e : SubPartial (eraseNeg (shrinkNeg uList F xs c) x) (eraseNeg c x) :=
            ⟨hsub.1, Finset.erase_subset_erase x hsub.2⟩
          exact hnot_obs (isObstruction_of_subPartial hsub_e hobs_m)
        · exact hmin x htail hxm

/-- Constructive correctness of `shrinkObstruction`: returns a provably minimal
    signed obstruction certificate contained in `c`. -/
theorem shrinkObstruction_minimal {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F] {c : SignedPartial U} (hc : IsObstruction F c) :
    SubPartial (shrinkObstruction uList F c) c ∧
      IsMinimalObstruction F (shrinkObstruction uList F c) := by
  let c₁ := shrinkPos uList F uList c
  obtain ⟨hsub1, _, hobs1, hpos1⟩ := shrinkPos_spec hu F uList c hc
  obtain ⟨hsub2, hpos2_eq, hobs2, hneg2⟩ := shrinkNeg_spec hu F uList c₁ hobs1
  refine ⟨subPartial_trans hsub2 hsub1, (isMinimalObstruction_iff_no_single_erase F _).mpr ⟨hobs2, ?_, ?_⟩⟩
  · intro x hxm hobs_e
    have hxc1 : x ∈ c₁.pos := hpos2_eq ▸ hxm
    have hsub_e : SubPartial (erasePos (shrinkNeg uList F uList c₁) x) (erasePos c₁ x) :=
      ⟨Finset.erase_subset_erase x hsub2.1, hsub2.2⟩
    exact hpos1 x (hu x) hxc1 (isObstruction_of_subPartial hsub_e hobs_e)
  · intro x hxm
    exact hneg2 x (hu x) hxm

/-- Constructive minimal-obstruction oracle built from `shrinkObstruction`. -/
def minimalObstructionOracle [Fintype U] (uList : List U) (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F] : ObstructionOracle U F where
  certify B hnot := shrinkObstruction uList F (ofComplete B)
  certify_extends B hnot :=
    extends_of_subPartial
      (shrinkObstruction_minimal hu F (infeasible_admits_obstruction hnot).2).1
      ((extends_ofComplete_iff B B).mpr rfl)
  certify_obstr B hnot :=
    (shrinkObstruction_minimal hu F (infeasible_admits_obstruction hnot).2).2.1

/-- Counterexample-guided minimum-cost acquisition loop parameterized by an arbitrary
    sound `ObstructionOracle`. -/
def signedCegisLoop (uList : List U) (F : Finset U → Prop) [DecidablePred F]
    (oracle : ObstructionOracle U F) (cost : U → ℕ) :
    ℕ → List (SignedPartial U) → Option (Finset U)
  | 0, _ => none
  | fuel + 1, K =>
      match minCostAvoiding uList cost K with
      | none => none
      | some B =>
          if hB : F B then
            some B
          else
            signedCegisLoop uList F oracle cost fuel (oracle.certify B hB :: K)

/-- Soundness and global optimality of `signedCegisLoop` (constructive, any fuel). -/
theorem signedCegisLoop_sound_optimal {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F]
    (oracle : ObstructionOracle U F) (cost : U → ℕ) :
    ∀ (fuel : ℕ) (K : List (SignedPartial U)) (B : Finset U),
      (∀ c ∈ K, IsObstruction F c) →
      signedCegisLoop uList F oracle cost fuel K = some B →
      IsMinCostFeasible F cost B
  | 0, _, _, _, h => (by first | cases h | exact absurd h (by simp))
  | fuel + 1, K, B, hKobs, h => by
      dsimp only [signedCegisLoop] at h
      cases hmin : minCostAvoiding uList cost K with
      | none => rw [hmin] at h; exact (by first | cases h | exact absurd h (by simp))
      | some B₀ =>
        rw [hmin] at h
        have hspec := minCostAvoiding_some_spec hu cost K hmin
        by_cases hFB₀ : F B₀
        · simp only [hFB₀, ↓reduceDIte, Option.some.injEq] at h
          rw [← h]
          refine ⟨hFB₀, fun B' hFB' => hspec.2 B' fun c hcK hext => hKobs c hcK B' hext hFB'⟩
        · simp only [hFB₀, ↓reduceDIte] at h
          have hKobs' : ∀ c ∈ oracle.certify B₀ hFB₀ :: K, IsObstruction F c := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | htail
            · exact oracle.certify_obstr B₀ hFB₀
            · exact hKobs c htail
          exact signedCegisLoop_sound_optimal hu F oracle cost fuel _ B hKobs' h

/-- Strict progress lemma: adding `oracle.certify B₀ hFB₀` strictly decreases the number
    of surviving candidate configurations avoiding `K`. -/
theorem signedCegis_strict_progress [Fintype U]
    {F : Finset U → Prop} (oracle : ObstructionOracle U F)
    (K : List (SignedPartial U)) {B₀ : Finset U}
    (hAv : AvoidsAll B₀ K) (hnot : ¬ F B₀) :
    (Finset.univ.filter (fun B : Finset U => AvoidsAll B (oracle.certify B₀ hnot :: K))).card <
      (Finset.univ.filter (fun B : Finset U => AvoidsAll B K)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro B hB
    rw [Finset.mem_filter] at hB ⊢
    exact ⟨Finset.mem_univ B, fun c hcK => hB.2 c (List.mem_cons_of_mem _ hcK)⟩
  · intro heq
    have hmem : B₀ ∈ Finset.univ.filter (fun B : Finset U => AvoidsAll B K) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ B₀, hAv⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact hmem.2 (oracle.certify B₀ hnot) List.mem_cons_self (oracle.certify_extends B₀ hnot)

/-- Termination and completeness of `signedCegisLoop`: given fuel exceeding the number of
    surviving candidates, returns `some B` (globally minimum-cost feasible) if `F` is
    satisfiable, and `none` if `F` is unsatisfiable (100% constructive). -/
theorem signedCegisLoop_complete [Fintype U] {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F]
    (oracle : ObstructionOracle U F) (cost : U → ℕ) :
    ∀ (fuel : ℕ) (K : List (SignedPartial U)),
      (∀ c ∈ K, IsObstruction F c) →
      (Finset.univ.filter (fun B : Finset U => AvoidsAll B K)).card < fuel →
      ((∃ B : Finset U, F B) →
        ∃ B : Finset U, signedCegisLoop uList F oracle cost fuel K = some B ∧
          IsMinCostFeasible F cost B) ∧
      ((∀ B : Finset U, ¬ F B) →
        signedCegisLoop uList F oracle cost fuel K = none)
  | 0, _, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | fuel + 1, K, hKobs, hlt => by
      constructor
      · rintro ⟨B_wit, hFB_wit⟩
        have hAv_wit : AvoidsAll B_wit K := fun c hcK hext => hKobs c hcK B_wit hext hFB_wit
        cases hmin : minCostAvoiding uList cost K with
        | none =>
          exact False.elim (minCostAvoiding_none_spec hu cost K hmin B_wit hAv_wit)
        | some B₀ =>
          have hspec := minCostAvoiding_some_spec hu cost K hmin
          by_cases hFB₀ : F B₀
          · have hret : signedCegisLoop uList F oracle cost (fuel + 1) K = some B₀ := by
              simp only [signedCegisLoop, hmin, hFB₀, ↓reduceDIte]
            exact ⟨B₀, hret, signedCegisLoop_sound_optimal hu F oracle cost (fuel + 1) K B₀ hKobs hret⟩
          · have hKobs' : ∀ c ∈ oracle.certify B₀ hFB₀ :: K, IsObstruction F c := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | htail
              · exact oracle.certify_obstr B₀ hFB₀
              · exact hKobs c htail
            have hdrop := signedCegis_strict_progress oracle K hspec.1 hFB₀
            have hlt' : (Finset.univ.filter (fun B : Finset U =>
                AvoidsAll B (oracle.certify B₀ hFB₀ :: K))).card < fuel := by omega
            obtain ⟨B_opt, hret, hopt⟩ :=
              (signedCegisLoop_complete hu F oracle cost fuel _ hKobs' hlt').1 ⟨B_wit, hFB_wit⟩
            refine ⟨B_opt, ?_, hopt⟩
            simp only [signedCegisLoop, hmin, hFB₀, ↓reduceDIte]
            exact hret
      · intro hnone
        cases hret : signedCegisLoop uList F oracle cost (fuel + 1) K with
        | none => rfl
        | some B =>
          have hopt := signedCegisLoop_sound_optimal hu F oracle cost (fuel + 1) K B hKobs hret
          exact False.elim (hnone B hopt.1)

/-- Top-level signed CEGIS algorithm with exact `2^|U| + 1` fuel bound. -/
def signedCegis [Fintype U] (uList : List U) (F : Finset U → Prop) [DecidablePred F]
    (oracle : ObstructionOracle U F) (cost : U → ℕ) : Option (Finset U) :=
  signedCegisLoop uList F oracle cost (2 ^ Fintype.card U + 1) []

theorem signedCegis_total_correct [Fintype U] {uList : List U} (hu : ∀ x : U, x ∈ uList)
    (F : Finset U → Prop) [DecidablePred F]
    (oracle : ObstructionOracle U F) (cost : U → ℕ) :
    ((∃ B : Finset U, F B) →
      ∃ B : Finset U, signedCegis uList F oracle cost = some B ∧ IsMinCostFeasible F cost B) ∧
    ((∀ B : Finset U, ¬ F B) →
      signedCegis uList F oracle cost = none) := by
  apply signedCegisLoop_complete hu F oracle cost (2 ^ Fintype.card U + 1) [] (fun _ h => by cases h)
  have hle : (Finset.univ.filter (fun B : Finset U => AvoidsAll B [])).card ≤
      (Finset.univ : Finset (Finset U)).card := Finset.card_filter_le _ _
  rw [Finset.card_univ, Fintype.card_finset] at hle
  omega

end SignedCEGIS

/-! ## Section 6: Exact completion count — full-configuration exclusion vs. partial certificates -/

/-- Exact number of complete configurations excluded by a signed partial certificate `c`:
    `|{B : Finset U // Extends B c}| = 2 ^ (|U| - |c.pos| - |c.neg|)` (100% constructive). -/
theorem card_completions_of_partial {U : Type u} [Fintype U] [DecidableEq U]
    (c : SignedPartial U) :
    Fintype.card {B : Finset U // Extends B c} = 2 ^ (Fintype.card U - c.size) := by
  let free : Finset U := Finset.univ \ (c.pos ∪ c.neg)
  have hfree_card : free.card = Fintype.card U - c.size := by
    have hunion : free ∪ (c.pos ∪ c.neg) = Finset.univ := by
      ext x
      by_cases hx : x ∈ c.pos ∪ c.neg <;> simp [free, hx]
    have hdisj : Disjoint free (c.pos ∪ c.neg) :=
      Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp hx).2
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Finset.card_union_of_disjoint c.disjoint] at h1
    unfold SignedPartial.size
    omega
  let e : {B : Finset U // Extends B c} ≃ ({x : U // x ∈ free} → Bool) :=
    { toFun := fun ⟨B, _⟩ x => decide (x.val ∈ B)
      invFun := fun f =>
        ⟨c.pos ∪ free.filter (fun x => if h : x ∈ free then f ⟨x, h⟩ else false),
         ⟨Finset.subset_union_left, Finset.disjoint_left.mpr fun x hx hxn => by
            rcases Finset.mem_union.mp hx with hxp | hxf
            · exact Finset.disjoint_left.mp c.disjoint hxp hxn
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxf).1).2 (Finset.mem_union_right _ hxn)⟩⟩
      left_inv := fun ⟨B, hpos, hneg⟩ => Subtype.ext (by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hxp : x ∈ c.pos
        · exact ⟨fun _ => hpos hxp, fun _ => Or.inl hxp⟩
        · by_cases hxn : x ∈ c.neg
          · constructor
            · rintro (h | ⟨hxfree, _⟩)
              · exact False.elim (hxp h)
              · exact False.elim ((Finset.mem_sdiff.mp hxfree).2 (Finset.mem_union_right _ hxn))
            · intro hxB
              exact False.elim (Finset.disjoint_left.mp hneg hxB hxn)
          · have hxfree : x ∈ free :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by
                rcases Finset.mem_union.mp h with h1 | h2
                · exact hxp h1
                · exact hxn h2⟩
            constructor
            · rintro (h | ⟨_, hdec⟩)
              · exact False.elim (hxp h)
              · simp only [hxfree, ↓reduceDIte] at hdec
                exact of_decide_eq_true hdec
            · intro hxB
              right
              refine ⟨hxfree, ?_⟩
              simp only [hxfree, ↓reduceDIte]
              exact decide_eq_true hxB)
      right_inv := fun f => funext fun ⟨x, hx⟩ => by
        have hxp : x ∉ c.pos := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
        have hiff : x ∈ c.pos ∪ free.filter (fun y => if h : y ∈ free then f ⟨y, h⟩ else false) ↔
            f ⟨x, hx⟩ = true := by
          simp only [Finset.mem_union, Finset.mem_filter, hxp, false_or, hx, true_and, ↓reduceDIte]
        cases hfx : f ⟨x, hx⟩
        · exact decide_eq_false (fun h => (by first | cases (hfx.symm.trans (hiff.mp h)) | exact absurd (hfx.symm.trans (hiff.mp h)) (by simp)))
        · exact decide_eq_true (hiff.mpr hfx) }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hfree_card]

/-- Full-configuration exclusion always blocks exactly `1` configuration. -/
theorem card_completions_ofComplete {U : Type u} [Fintype U] [DecidableEq U] (B : Finset U) :
    Fintype.card {B' : Finset U // Extends B' (ofComplete B)} = 1 := by
  rw [card_completions_of_partial, ofComplete_size, Nat.sub_self, pow_zero]

/- Exponential separation between partial obstruction certificates and full-configuration
    exclusion: on `Fin (n + 1)` with `F B := 0 ∉ B`, a single partial certificate `({0}, ∅)`
    excludes all `2^n` infeasible configurations, whereas any list of fewer than `2^n`
    full-configuration exclusions leaves at least one infeasible configuration unexcluded. -/
namespace SeparationPartialVsFull

def forbid0 (n : ℕ) (B : Finset (Fin (n + 1))) : Prop :=
  (0 : Fin (n + 1)) ∉ B

def singleCert (n : ℕ) : SignedPartial (Fin (n + 1)) :=
  purePosPartial {(0 : Fin (n + 1))}

theorem singleCert_blocks_all_infeasible (n : ℕ) (B : Finset (Fin (n + 1))) :
    ¬ forbid0 n B ↔ Extends B (singleCert n) := by
  unfold forbid0 singleCert purePosPartial Extends
  constructor
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈ B := Classical.byContradiction h
    exact ⟨Finset.singleton_subset_iff.mpr h0, Finset.disjoint_left.mpr fun _ _ h => absurd h (Finset.notMem_empty _)⟩
  · rintro ⟨hsub, _⟩ hnot
    exact hnot (Finset.singleton_subset_iff.mp hsub)

theorem singleCert_excludes_exp (n : ℕ) :
    Fintype.card {B : Finset (Fin (n + 1)) // Extends B (singleCert n)} = 2 ^ n := by
  rw [card_completions_of_partial]
  have hsize : (singleCert n).size = 1 := by
    simp [singleCert, purePosPartial, SignedPartial.size]
  rw [hsize, Fintype.card_fin]
  simp

theorem full_exclusion_needs_exp_certificates (n : ℕ) (Ks : List (Finset (Fin (n + 1))))
    (hlt : Ks.length < 2 ^ n) :
    ∃ B : Finset (Fin (n + 1)), ¬ forbid0 n B ∧ AvoidsAll B (Ks.map ofComplete) := by
  let S_bad : Finset (Finset (Fin (n + 1))) :=
    Finset.univ.filter (fun B => Extends B (singleCert n))
  have hbad_card : S_bad.card = 2 ^ n := by
    have heq : Fintype.card {B : Finset (Fin (n + 1)) // Extends B (singleCert n)} = S_bad.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨B, hB⟩ => ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB⟩⟩
          invFun := fun ⟨B, hB⟩ => ⟨B, (Finset.mem_filter.mp hB).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← heq, singleCert_excludes_exp]
  have hks_card : Ks.toFinset.card ≤ Ks.length := List.toFinset_card_le Ks
  have hnot_sub : ¬ S_bad ⊆ Ks.toFinset := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨B, hBbad, hBnotK⟩ := Finset.not_subset.mp hnot_sub
  have hBext : Extends B (singleCert n) := (Finset.mem_filter.mp hBbad).2
  refine ⟨B, (singleCert_blocks_all_infeasible n B).mpr hBext, fun c hc hext => ?_⟩
  rcases List.mem_map.mp hc with ⟨K₀, hK₀, rfl⟩
  have hBK₀ : B = K₀ := (extends_ofComplete_iff B K₀).mp hext
  exact hBnotK (List.mem_toFinset.mpr (hBK₀ ▸ hK₀))

end SeparationPartialVsFull

/-! ## Section 7: Nonmonotone countermodels defeating positive hitting constraints -/

/- Countermodel 1 (exact-one / XOR on `Bool`):
    `F_xor B := B.card = 1` is neither upward-closed nor downward-closed, CANNOT be
    represented by positive hitting constraints (nor negative-only constraints),
    and is exactly characterized by the two minimal obstructions `(∅, univ)` and `(univ, ∅)`. -/
namespace CountermodelXorNonmonotone

def F_xor (B : Finset Bool) : Prop := B.card = 1

instance (B : Finset Bool) : Decidable (F_xor B) := inferInstanceAs (Decidable (B.card = 1))

theorem not_upwardClosed : ¬ UpwardClosed F_xor := by
  intro hup
  have h1 : F_xor ({false} : Finset Bool) := by decide
  have h2 : F_xor (Finset.univ : Finset Bool) := hup {false} Finset.univ (Finset.subset_univ _) h1
  exact absurd h2 (by decide)

theorem not_downwardClosed : ¬ DownwardClosed F_xor := by
  intro hdn
  have h1 : F_xor ({false} : Finset Bool) := by decide
  have h2 : F_xor (∅ : Finset Bool) := hdn {false} ∅ (Finset.empty_subset _) h1
  exact absurd h2 (by decide)

theorem no_positive_hitting_representation :
    ¬ ∃ ℋ : Set (Finset Bool), ∀ B : Finset Bool, F_xor B ↔ ∀ H ∈ ℋ, (B ∩ H).Nonempty :=
  fun h => not_upwardClosed ((positive_literals_suffice_iff_upwardClosed F_xor).2.mpr h)

theorem no_negative_only_representation :
    ¬ ∃ ℱ : Set (Finset Bool), ∀ B : Finset Bool, F_xor B ↔ ∀ K ∈ ℱ, ¬ K ⊆ B :=
  fun h => not_downwardClosed ((negative_literals_suffice_iff_downwardClosed F_xor).2.mpr h)

def m_empty : SignedPartial Bool := pureNegPartial Finset.univ
def m_full  : SignedPartial Bool := purePosPartial Finset.univ

theorem exact_two_signed_clauses (B : Finset Bool) :
    F_xor B ↔ SatisfiesBlockingClause B m_empty ∧ SatisfiesBlockingClause B m_full := by
  rw [m_empty, m_full, blockingClause_pureNeg_iff_hits, blockingClause_purePos_iff_not_subset]
  unfold F_xor
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B
  · have hB : B = Finset.univ := by ext b; cases b <;> simp [hf, ht]
    subst hB; decide
  · have hB : B = {false} := by ext b; cases b <;> simp [hf, ht]
    subst hB; decide
  · have hB : B = {true} := by ext b; cases b <;> simp [hf, ht]
    subst hB; decide
  · have hB : B = ∅ := by ext b; cases b <;> simp [hf, ht]
    subst hB; decide

end CountermodelXorNonmonotone

/- Countermodel 2 (implication `false ∈ B → true ∈ B` on `Bool`):
    neither positive-only nor negative-only clauses suffice, and its UNIQUE minimal
    signed obstruction certificate `({false}, {true})` genuinely mixes both signs
    (`pos ≠ ∅` and `neg ≠ ∅`), corresponding to the Horn clause `¬false ∨ true`. -/
namespace CountermodelMixedSignMinimal

def F_imp (B : Finset Bool) : Prop := false ∈ B → true ∈ B

instance (B : Finset Bool) : Decidable (F_imp B) := inferInstanceAs (Decidable (false ∈ B → true ∈ B))

def m_horn : SignedPartial Bool where
  pos := {false}
  neg := {true}
  disjoint := Finset.disjoint_left.mpr fun x hx hy => by
    rw [Finset.mem_singleton.mp hx] at hy
    exact absurd (Finset.mem_singleton.mp hy) (by decide)

theorem no_positive_hitting_representation :
    ¬ ∃ ℋ : Set (Finset Bool), ∀ B : Finset Bool, F_imp B ↔ ∀ H ∈ ℋ, (B ∩ H).Nonempty := by
  intro h
  have hup := (positive_literals_suffice_iff_upwardClosed F_imp).2.mpr h
  have hbad : F_imp ({false} : Finset Bool) := hup ∅ {false} (Finset.empty_subset _) (by decide)
  exact absurd hbad (by decide)

theorem m_horn_minimal_mixed :
    IsMinimalObstruction F_imp m_horn ∧ m_horn.pos ≠ ∅ ∧ m_horn.neg ≠ ∅ := by
  refine ⟨(isMinimalObstruction_iff_no_single_erase F_imp m_horn).mpr ⟨?_, ?_, ?_⟩,
    by decide, by decide⟩
  · intro B ⟨hpos, hneg⟩ hFB
    have hf : false ∈ B := Finset.singleton_subset_iff.mp hpos
    have ht : true ∈ B := hFB hf
    exact Finset.disjoint_left.mp hneg ht (Finset.mem_singleton_self true)
  · intro x hx hobs
    have hxf : x = false := Finset.mem_singleton.mp hx
    subst hxf
    refine hobs ∅ ⟨?_, Finset.disjoint_left.mpr fun _ h => absurd h (Finset.notMem_empty _)⟩ (by decide)
    simp [erasePos, m_horn]
  · intro x hx hobs
    have hxt : x = true := Finset.mem_singleton.mp hx
    subst hxt
    refine hobs Finset.univ ⟨Finset.subset_univ _, ?_⟩ (by decide)
    simp [eraseNeg, m_horn]

theorem exact_single_mixed_clause (B : Finset Bool) :
    F_imp B ↔ SatisfiesBlockingClause B m_horn := by
  rw [satisfiesBlockingClause_iff_not_extends]
  unfold F_imp Extends m_horn
  simp only [Finset.singleton_subset_iff, Finset.disjoint_singleton_right]
  by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;> simp [hf, ht]

end CountermodelMixedSignMinimal

end NonmonotoneAcquisition

#print axioms NonmonotoneAcquisition.extends_ofComplete_iff
#print axioms NonmonotoneAcquisition.infeasible_admits_obstruction
#print axioms NonmonotoneAcquisition.exists_minimal_obstruction_below
#print axioms NonmonotoneAcquisition.infeasible_admits_minimal_obstruction
#print axioms NonmonotoneAcquisition.feasible_iff_no_minimal_obstruction
#print axioms NonmonotoneAcquisition.isMinimalObstruction_iff_no_single_erase
#print axioms NonmonotoneAcquisition.satisfiesBlockingClause_iff_not_extends
#print axioms NonmonotoneAcquisition.evalClause_blockingClauseList
#print axioms NonmonotoneAcquisition.feasible_iff_all_minimal_clauses
#print axioms NonmonotoneAcquisition.positive_literals_suffice_iff_upwardClosed
#print axioms NonmonotoneAcquisition.negative_literals_suffice_iff_downwardClosed
#print axioms NonmonotoneAcquisition.monotone_hitting_set_specialization
#print axioms NonmonotoneAcquisition.shrinkObstruction_minimal
#print axioms NonmonotoneAcquisition.signedCegisLoop_sound_optimal
#print axioms NonmonotoneAcquisition.signedCegis_strict_progress
#print axioms NonmonotoneAcquisition.signedCegisLoop_complete
#print axioms NonmonotoneAcquisition.signedCegis_total_correct
#print axioms NonmonotoneAcquisition.card_completions_of_partial
#print axioms NonmonotoneAcquisition.card_completions_ofComplete
#print axioms NonmonotoneAcquisition.SeparationPartialVsFull.singleCert_excludes_exp
#print axioms NonmonotoneAcquisition.SeparationPartialVsFull.full_exclusion_needs_exp_certificates
#print axioms NonmonotoneAcquisition.CountermodelXorNonmonotone.no_positive_hitting_representation
#print axioms NonmonotoneAcquisition.CountermodelXorNonmonotone.exact_two_signed_clauses
#print axioms NonmonotoneAcquisition.CountermodelMixedSignMinimal.no_positive_hitting_representation
#print axioms NonmonotoneAcquisition.CountermodelMixedSignMinimal.m_horn_minimal_mixed
#print axioms NonmonotoneAcquisition.CountermodelMixedSignMinimal.exact_single_mixed_clause