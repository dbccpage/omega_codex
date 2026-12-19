/-
  Aleph/IR/NormalForm.lean
  Ledger IDs: A04 (restricted-context quotient), A05 (hitting-profile NF),
  A06 (maximal saturated representative), A07 (observable-region theorem).
  Core Lean 4 only (`import Init`). Zero `sorry`, zero `admit`, zero custom axioms.
-/

import Init

namespace Aleph.IR

/-- Predicate representation of a set over `α` (zero-Mathlib core Lean 4). -/
abbrev Pred (α : Type) : Type := α → Prop

def Subset {α : Type} (A B : Pred α) : Prop := ∀ x : α, A x → B x
def Inter {α : Type} (A B : Pred α) : Pred α := fun x => A x ∧ B x
def NonemptyP {α : Type} (A : Pred α) : Prop := ∃ x : α, A x
def UnivP {α : Type} : Pred α := fun _ => True
def EmptyP {α : Type} : Pred α := fun _ => False
def SingletonP {α : Type} (x : α) : Pred α := fun y => y = x

theorem pred_ext {α : Type} {A B : Pred α} (h : ∀ x, A x ↔ B x) : A = B :=
  funext fun x => propext (h x)

theorem subset_antisymm {α : Type} {A B : Pred α}
    (h1 : Subset A B) (h2 : Subset B A) : A = B :=
  pred_ext fun x => ⟨h1 x, h2 x⟩

/-- Intersection of a finite list of module predicates. -/
def interList {Ω : Type} : List (Pred Ω) → Pred Ω
  | [] => UnivP
  | D :: ds => Inter D (interList ds)

/-- Restricted-context closure `L = { C ∩ D₁ ∩ ... ∩ Dₙ : C ∈ K, Dᵢ ∈ M }`. -/
def L {Ω : Type} (K M : Pred (Pred Ω)) : Pred (Pred Ω) :=
  fun E => ∃ C, K C ∧ ∃ ds : List (Pred Ω), (∀ D, D ∈ ds → M D) ∧ E = Inter C (interList ds)

/-- A04: Restricted-context observational equivalence. -/
def equivL {Ω : Type} (F : Pred (Pred Ω)) (A B : Pred Ω) : Prop :=
  ∀ E, F E → (NonemptyP (Inter A E) ↔ NonemptyP (Inter B E))

/-- A05: Hitting-profile normal form `Φ_F(A) = { E ∈ F : A ∩ E ≠ ∅ }`. -/
def profile {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) : Pred (Pred Ω) :=
  fun E => F E ∧ NonemptyP (Inter A E)

/-- A05: `Φ_F` is a complete invariant for `equivL`. -/
theorem profile_complete_invariant {Ω : Type} (F : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL F A B ↔ profile F A = profile F B := by
  constructor
  · intro h
    apply pred_ext
    intro E
    constructor
    · rintro ⟨hE, hne⟩; exact ⟨hE, (h E hE).mp hne⟩
    · rintro ⟨hE, hne⟩; exact ⟨hE, (h E hE).mpr hne⟩
  · intro h E hE
    have hE' : profile F A E ↔ profile F B E := by rw [h]
    constructor
    · intro hne; exact (hE'.mp ⟨hE, hne⟩).2
    · intro hne; exact (hE'.mpr ⟨hE, hne⟩).2

/-- Point signature `σ_F(x) = { E ∈ F : x ∈ E }`. -/
def sigL {Ω : Type} (F : Pred (Pred Ω)) (x : Ω) : Pred (Pred Ω) :=
  fun E => F E ∧ E x

/-- A06: Maximal saturated representative `Sat_F(A) = { x : σ_F(x) ⊆ Φ_F(A) }`. -/
def satL {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) : Pred Ω :=
  fun x => Subset (sigL F x) (profile F A)

theorem subset_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    Subset A (satL F A) :=
  fun x hx _ hE => ⟨hE.1, ⟨x, hx, hE.2⟩⟩

theorem profile_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    profile F (satL F A) = profile F A := by
  apply pred_ext
  intro E
  constructor
  · rintro ⟨hE, x, hxSat, hxE⟩
    exact hxSat E ⟨hE, hxE⟩
  · rintro ⟨hE, x, hxA, hxE⟩
    exact ⟨hE, x, subset_sat F A x hxA, hxE⟩

theorem sat_mono {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω} (hAB : Subset A B) :
    Subset (satL F A) (satL F B) := by
  intro x hx E hE
  obtain ⟨hE1, y, hyA, hyE⟩ := hx E hE
  exact ⟨hE1, y, hAB y hyA, hyE⟩

theorem sat_idem {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    satL F (satL F A) = satL F A := by
  apply subset_antisymm
  · intro x hx E hE
    have h1 : profile F (satL F A) E := hx E hE
    rw [profile_sat F A] at h1
    exact h1
  · exact sat_mono F (subset_sat F A)

theorem equivL_sat {Ω : Type} (F : Pred (Pred Ω)) (A : Pred Ω) :
    equivL F A (satL F A) :=
  (profile_complete_invariant F A (satL F A)).mpr (profile_sat F A).symm

theorem subset_sat_of_equivL {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω}
    (h : equivL F A B) : Subset B (satL F A) := by
  intro x hx E hE
  exact ⟨hE.1, (h E hE.1).mpr ⟨x, hx, hE.2⟩⟩

theorem sat_unique_maximal {Ω : Type} (F : Pred (Pred Ω)) {A B : Pred Ω}
    (hB : equivL F A B) (hmax : ∀ C : Pred Ω, equivL F A C → Subset C B) :
    B = satL F A :=
  subset_antisymm (subset_sat_of_equivL F hB) (hmax (satL F A) (equivL_sat F A))

/-- Observable region `U_K = ⋃_{C ∈ K} C`. -/
def UK {Ω : Type} (K : Pred (Pred Ω)) : Pred Ω :=
  fun x => ∃ C, K C ∧ C x

theorem mem_L_univ_iff {Ω : Type} (K : Pred (Pred Ω)) (E : Pred Ω) :
    L K UnivP E ↔ ∃ C, K C ∧ Subset E C := by
  constructor
  · rintro ⟨C, hC, ds, -, rfl⟩
    exact ⟨C, hC, fun _ hx => hx.1⟩
  · rintro ⟨C, hC, hEC⟩
    refine ⟨C, hC, [E], fun _ _ => trivial, ?_⟩
    apply pred_ext
    intro x
    exact ⟨fun hx => ⟨hEC x hx, hx, trivial⟩, fun h => h.2.1⟩

theorem equivL_L_univ_iff {Ω : Type} (K : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL (L K UnivP) A B ↔ ∀ C, K C → Inter A C = Inter B C := by
  constructor
  · intro h C hC
    apply pred_ext
    intro x
    have hE : L K UnivP (SingletonP x) → (NonemptyP (Inter A (SingletonP x)) ↔
        NonemptyP (Inter B (SingletonP x))) := h (SingletonP x)
    constructor
    · rintro ⟨hxA, hxC⟩
      have hmem : L K UnivP (SingletonP x) :=
        (mem_L_univ_iff K (SingletonP x)).mpr ⟨C, hC, fun y hy => by subst hy; exact hxC⟩
      obtain ⟨y, hyB, hyx⟩ := (hE hmem).mp ⟨x, hxA, rfl⟩
      subst hyx
      exact ⟨hyB, hxC⟩
    · rintro ⟨hxB, hxC⟩
      have hmem : L K UnivP (SingletonP x) :=
        (mem_L_univ_iff K (SingletonP x)).mpr ⟨C, hC, fun y hy => by subst hy; exact hxC⟩
      obtain ⟨y, hyA, hyx⟩ := (hE hmem).mpr ⟨x, hxB, rfl⟩
      subst hyx
      exact ⟨hyA, hxC⟩
  · intro h E hE
    obtain ⟨C, hC, hEC⟩ := (mem_L_univ_iff K E).mp hE
    have hEq : Inter A E = Inter B E := by
      apply pred_ext
      intro y
      have hAC : Inter A C y ↔ Inter B C y := by rw [h C hC]
      constructor
      · rintro ⟨hyA, hyE⟩; exact ⟨(hAC.mp ⟨hyA, hEC y hyE⟩).1, hyE⟩
      · rintro ⟨hyB, hyE⟩; exact ⟨(hAC.mpr ⟨hyB, hEC y hyE⟩).1, hyE⟩
    rw [hEq]

/-- A07 (Observable-Region Theorem): under unrestricted modules, equivalence is equality on `U_K`. -/
theorem equivL_unrestricted {Ω : Type} (K : Pred (Pred Ω)) (A B : Pred Ω) :
    equivL (L K UnivP) A B ↔ Inter A (UK K) = Inter B (UK K) := by
  rw [equivL_L_univ_iff]
  constructor
  · intro h
    apply pred_ext
    intro x
    constructor
    · rintro ⟨hxA, C, hC, hxC⟩
      have hxAC : Inter A C x := ⟨hxA, hxC⟩
      rw [h C hC] at hxAC
      exact ⟨hxAC.1, C, hC, hxC⟩
    · rintro ⟨hxB, C, hC, hxC⟩
      have hxBC : Inter B C x := ⟨hxB, hxC⟩
      rw [← h C hC] at hxBC
      exact ⟨hxBC.1, C, hC, hxC⟩
  · intro h C hC
    apply pred_ext
    intro x
    have hxUK : Inter A (UK K) x ↔ Inter B (UK K) x := by rw [h]
    constructor
    · rintro ⟨hxA, hxC⟩; exact ⟨(hxUK.mp ⟨hxA, C, hC, hxC⟩).1, hxC⟩
    · rintro ⟨hxB, hxC⟩; exact ⟨(hxUK.mpr ⟨hxB, C, hC, hxC⟩).1, hxC⟩

/-- A07 (Corollary): full recovery holds if and only if `U_K` covers the entire universe. -/
theorem full_recovery_iff {Ω : Type} (K : Pred (Pred Ω)) :
    (∀ A B : Pred Ω, equivL (L K UnivP) A B ↔ A = B) ↔ UK K = UnivP := by
  constructor
  · intro h
    apply pred_ext
    intro x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    apply Classical.byContradiction
    intro hx
    have hUK : Inter (EmptyP : Pred Ω) (UK K) = Inter (SingletonP x) (UK K) := by
      apply pred_ext
      intro y
      constructor
      · intro hy; exact False.elim hy.1
      · rintro ⟨hy, hyUK⟩
        subst hy
        exact absurd hyUK hx
    have heq : (EmptyP : Pred Ω) = SingletonP x :=
      (h EmptyP (SingletonP x)).mp ((equivL_unrestricted K EmptyP (SingletonP x)).mpr hUK)
    have hmem : (SingletonP x) x := rfl
    rw [← heq] at hmem
    exact hmem
  · intro hUK A B
    rw [equivL_unrestricted, hUK]
    constructor
    · intro h
      apply pred_ext
      intro x
      have hx : Inter A UnivP x ↔ Inter B UnivP x := by rw [h]
      exact ⟨fun ha => (hx.mp ⟨ha, trivial⟩).1, fun hb => (hx.mpr ⟨hb, trivial⟩).1⟩
    · intro h; rw [h]

end Aleph.IR
