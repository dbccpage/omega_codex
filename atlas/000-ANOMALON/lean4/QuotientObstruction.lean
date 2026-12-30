import Mathlib

namespace QuotientObstruction

universe u v w z k

/-! ## Section 1: Core definitions and fundamental inclusion -/

/-- The observation fiber of `q : X → Y` over `y : Y`. -/
def fiber {X : Type u} {Y : Type v} (q : X → Y) (y : Y) : Set X :=
  q ⁻¹' {y}

/-- The intersection discrepancy `Δ(q, A) = (⋂ i, q(A_i)) \ q(⋂ i, A_i)`. -/
def discrepancy {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) : Set Y :=
  (⋂ i, q '' A i) \ (q '' (⋂ i, A i))

/-- Exact preservation of the intersection `⋂ i, A_i` under `q`. -/
def PreservesInter {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) : Prop :=
  q '' (⋂ i, A i) = ⋂ i, q '' A i

/-- Saturation of `S ⊆ X` under `q`: `q⁻¹(q(S)) = S`. -/
def Saturated {X : Type u} {Y : Type v} (q : X → Y) (S : Set X) : Prop :=
  q ⁻¹' (q '' S) = S

/-- `q₁` refines `q₂` when `q₁`-indistinguishability implies `q₂`-indistinguishability. -/
def Refines {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
    (q₁ : X → Y₁) (q₂ : X → Y₂) : Prop :=
  ∀ ⦃x x' : X⦄, q₁ x = q₁ x' → q₂ x = q₂ x'

/-- Genuine incompatibility `(⋂ i, A_i) = ∅` concealed as apparent compatibility under `q`. -/
def ConcealsIncompatibility {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) : Prop :=
  (⋂ i, A i) = ∅ ∧ (⋂ i, q '' A i).Nonempty

private theorem set_eq_empty_iff {α : Type u} {s : Set α} :
    s = ∅ ↔ ∀ x : α, x ∉ s := by
  constructor
  · intro h x hx
    rw [h] at hx
    exact hx
  · intro h
    ext x
    exact ⟨fun hx => h x hx, fun hx => False.elim hx⟩

@[simp]
theorem mem_fiber_iff {X : Type u} {Y : Type v} (q : X → Y) (y : Y) (x : X) :
    x ∈ fiber q y ↔ q x = y :=
  Iff.rfl

/-- Fundamental inclusion: `q(⋂ i, A_i) ⊆ ⋂ i, q(A_i)` (constructive, arbitrary `X, Y, ι`). -/
theorem image_iInter_subset {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) :
    q '' (⋂ i, A i) ⊆ ⋂ i, q '' A i := by
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [Set.mem_iInter] at hx ⊢
  intro i
  exact ⟨x, hx i, rfl⟩

/-- Constructive direction: intersection preservation implies empty discrepancy. -/
theorem discrepancy_eq_empty_of_preservesInter {X : Type u} {Y : Type v} {ι : Sort k}
    {q : X → Y} {A : ι → Set X} (h : PreservesInter q A) :
    discrepancy q A = ∅ := by
  rw [set_eq_empty_iff]
  rintro y ⟨hy_inter, hy_not⟩
  rw [← h] at hy_inter
  exact hy_not hy_inter

/-- Classical converse: empty discrepancy implies intersection preservation. -/
theorem preservesInter_of_discrepancy_eq_empty {X : Type u} {Y : Type v} {ι : Sort k}
    {q : X → Y} {A : ι → Set X} (h : discrepancy q A = ∅) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  exact Classical.byContradiction fun hnot =>
    (set_eq_empty_iff.mp h) y ⟨hy, hnot⟩

theorem preservesInter_iff_discrepancy_eq_empty {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) :
    PreservesInter q A ↔ discrepancy q A = ∅ :=
  ⟨discrepancy_eq_empty_of_preservesInter, preservesInter_of_discrepancy_eq_empty⟩

/-! ## Section 2: Fiber characterization (Requirement 1) and degenerate cases -/

/-- Exact fiber characterization of membership in `Δ(q, A)` (constructive, arbitrary `X, Y, ι`). -/
theorem mem_discrepancy_iff_fiber {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) (y : Y) :
    y ∈ discrepancy q A ↔
      (∀ i : ι, (fiber q y ∩ A i).Nonempty) ∧ (fiber q y ∩ (⋂ i, A i)) = ∅ := by
  constructor
  · rintro ⟨hy_inter, hy_not⟩
    rw [Set.mem_iInter] at hy_inter
    refine ⟨fun i => ?_, ?_⟩
    · rcases hy_inter i with ⟨x, hxA, hxq⟩
      exact ⟨x, hxq, hxA⟩
    · rw [set_eq_empty_iff]
      rintro x ⟨hxq, hxA⟩
      exact hy_not ⟨x, hxA, hxq⟩
  · rintro ⟨hmeet, hdisj⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_iInter]
      intro i
      rcases hmeet i with ⟨x, hxq, hxA⟩
      exact ⟨x, hxA, hxq⟩
    · rintro ⟨x, hxA, hxq⟩
      exact (set_eq_empty_iff.mp hdisj) x ⟨hxq, hxA⟩

/-- Requirement 1: A discrepancy exists iff some observation fiber meets every `A_i`
    yet has empty intersection with `⋂ i, A_i` (constructive). -/
theorem discrepancy_nonempty_iff_fiber {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) (A : ι → Set X) :
    (discrepancy q A).Nonempty ↔
      ∃ y : Y, (∀ i : ι, (fiber q y ∩ A i).Nonempty) ∧ (fiber q y ∩ (⋂ i, A i)) = ∅ := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (mem_discrepancy_iff_fiber q A y).mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (mem_discrepancy_iff_fiber q A y).mpr hy⟩

/-- Degenerate case (empty indexing family): `Δ(q, A)` is the complement of the range of `q`. -/
theorem mem_discrepancy_of_isEmpty_index {X : Type u} {Y : Type v} {ι : Sort k}
    [IsEmpty ι] (q : X → Y) (A : ι → Set X) (y : Y) :
    y ∈ discrepancy q A ↔ ¬ ∃ x : X, q x = y := by
  rw [mem_discrepancy_iff_fiber]
  constructor
  · rintro ⟨_, hdisj⟩ ⟨x, hxq⟩
    refine (set_eq_empty_iff.mp hdisj) x ⟨hxq, ?_⟩
    rw [Set.mem_iInter]
    intro i
    exact isEmptyElim i
  · intro hno
    refine ⟨fun i => isEmptyElim i, ?_⟩
    rw [set_eq_empty_iff]
    rintro x ⟨hxq, _⟩
    exact hno ⟨x, hxq⟩

/-- On an empty indexing family, intersection preservation is equivalent to surjectivity of `q`. -/
theorem preservesInter_of_isEmpty_index_iff_surjective {X : Type u} {Y : Type v} {ι : Sort k}
    [IsEmpty ι] (q : X → Y) (A : ι → Set X) :
    PreservesInter q A ↔ Function.Surjective q := by
  constructor
  · intro h y
    have hy : y ∈ ⋂ i, q '' A i := by
      rw [Set.mem_iInter]
      intro i
      exact isEmptyElim i
    rw [← h] at hy
    rcases hy with ⟨x, _, hxq⟩
    exact ⟨x, hxq⟩
  · intro hsurj
    apply Set.Subset.antisymm (image_iInter_subset q A)
    intro y _
    rcases hsurj y with ⟨x, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_iInter]
    intro i
    exact isEmptyElim i

/-- Degenerate case (subsingleton nonempty index): every map preserves 1-indexed intersections. -/
theorem preservesInter_of_unique {X : Type u} {Y : Type v} {ι : Sort k}
    [Unique ι] (q : X → Y) (A : ι → Set X) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hy default with ⟨x, hx, rfl⟩
  refine ⟨x, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  rw [Unique.eq_default i]
  exact hx

/-- Degenerate case (empty carrier, nonempty index): discrepancy is always empty. -/
theorem preservesInter_of_isEmpty_domain_nonempty_index {X : Type u} {Y : Type v} {ι : Sort k}
    [IsEmpty X] [Nonempty ι] (q : X → Y) (A : ι → Set X) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases ‹Nonempty ι› with ⟨i₀⟩
  rcases hy i₀ with ⟨x, _, _⟩
  exact isEmptyElim x

/-- Degenerate case (empty carrier, empty index): preservation holds iff `Y` is empty. -/
theorem preservesInter_of_isEmpty_domain_isEmpty_index_iff {X : Type u} {Y : Type v} {ι : Sort k}
    [IsEmpty X] [IsEmpty ι] (q : X → Y) (A : ι → Set X) :
    PreservesInter q A ↔ IsEmpty Y := by
  rw [preservesInter_of_isEmpty_index_iff_surjective]
  constructor
  · intro hsurj
    exact ⟨fun y => let ⟨x, _⟩ := hsurj y; isEmptyElim x⟩
  · intro _ y
    exact isEmptyElim y

/-! ## Section 3: Injectivity and bijectivity characterizations (Requirements 2 and 3) -/

/-- Injectivity implies preservation of every nonempty-indexed intersection (constructive). -/
theorem preservesInter_of_injective_nonempty {X : Type u} {Y : Type v} {ι : Sort k}
    [Nonempty ι] {q : X → Y} (hq : Function.Injective q) (A : ι → Set X) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases ‹Nonempty ι› with ⟨i₀⟩
  rcases hy i₀ with ⟨x₀, _, rfl⟩
  refine ⟨x₀, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  rcases hy i with ⟨xᵢ, hxᵢ, hqeq⟩
  rw [← hq hqeq]
  exact hxᵢ

/-- Preserving intersections indexed by any decidable type containing two distinct
    indices forces injectivity of `q` (constructive). -/
theorem injective_of_preservesInter_two_indices {X : Type u} {Y : Type v} {ι : Type w}
    [DecidableEq ι] {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {q : X → Y}
    (hpres : ∀ A : ι → Set X, PreservesInter q A) :
    Function.Injective q := by
  intro x₁ x₂ hq
  let A : ι → Set X := fun i => if i = i₁ then {x₁} else {x₂}
  have hmem : q x₁ ∈ ⋂ i, q '' A i := by
    rw [Set.mem_iInter]
    intro i
    by_cases hi : i = i₁
    · refine ⟨x₁, ?_, rfl⟩
      simp only [A, hi, ↓reduceIte, Set.mem_singleton_iff]
    · refine ⟨x₂, ?_, hq.symm⟩
      simp only [A, hi, ↓reduceIte, Set.mem_singleton_iff]
  rw [← hpres A] at hmem
  rcases hmem with ⟨x, hx, _⟩
  rw [Set.mem_iInter] at hx
  have h1 : x = x₁ := by
    have hx1 := hx i₁
    simp only [A, ↓reduceIte, Set.mem_singleton_iff] at hx1
    exact hx1
  have h2 : x = x₂ := by
    have hx2 := hx i₂
    have hne' : i₂ ≠ i₁ := hne.symm
    simp only [A, hne', ↓reduceIte, Set.mem_singleton_iff] at hx2
    exact hx2
  exact h1.symm.trans h2

/-- Requirement 2: Preservation of all nonempty-indexed intersections is equivalent
    to injectivity of `q` (constructive). -/
theorem preservesInter_nonempty_iff_injective {X : Type u} {Y : Type v} (q : X → Y) :
    (∀ (ι : Type w) [Nonempty ι] (A : ι → Set X), PreservesInter q A) ↔
      Function.Injective q := by
  constructor
  · intro hall
    have hbool : ∀ A : ULift.{w} Bool → Set X, PreservesInter q A :=
      fun A => hall (ULift.{w} Bool) A
    have hne : (ULift.up true : ULift.{w} Bool) ≠ ULift.up false := by
      intro h
      cases h
    exact injective_of_preservesInter_two_indices hne hbool
  · intro hq ι _ A
    exact preservesInter_of_injective_nonempty hq A

/-- Bijectivity implies preservation of all intersections including the empty family (constructive). -/
theorem preservesInter_of_bijective {X : Type u} {Y : Type v} {ι : Sort k}
    {q : X → Y} (hq : Function.Bijective q) (A : ι → Set X) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hq.2 y with ⟨x₀, rfl⟩
  refine ⟨x₀, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  rcases hy i with ⟨xᵢ, hxᵢ, hqeq⟩
  rw [← hq.1 hqeq]
  exact hxᵢ

/-- Requirement 3: Preservation of all intersections including the empty family is
    equivalent to bijectivity of `q` (constructive). -/
theorem preservesInter_all_iff_bijective {X : Type u} {Y : Type v} (q : X → Y) :
    (∀ (ι : Type w) (A : ι → Set X), PreservesInter q A) ↔ Function.Bijective q := by
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · exact (preservesInter_nonempty_iff_injective.{u, v, w} q).mp
        (fun ι _ A => hall ι A)
    · have hempty : PreservesInter q (PEmpty.elim : PEmpty.{w + 1} → Set X) :=
        hall PEmpty.{w + 1} PEmpty.elim
      exact (preservesInter_of_isEmpty_index_iff_surjective q PEmpty.elim).mp hempty
  · intro hq ι A
    exact preservesInter_of_bijective hq A

/-- Separation between Requirements 2 and 3: an injective non-surjective map preserves
    all nonempty intersections while creating discrepancy `{none}` on the empty family. -/
theorem injective_nonSurjective_separates_empty_index :
    let q : Bool → Option Bool := some
    (∀ (ι : Type w) [Nonempty ι] (A : ι → Set Bool), PreservesInter q A) ∧
      discrepancy q (PEmpty.elim : PEmpty.{w + 1} → Set Bool) = {none} ∧
      ¬ PreservesInter q (PEmpty.elim : PEmpty.{w + 1} → Set Bool) := by
  dsimp only
  have hinj : Function.Injective (some : Bool → Option Bool) := fun _ _ h => Option.some.inj h
  refine ⟨fun ι _ A => preservesInter_of_injective_nonempty hinj A, ?_, ?_⟩
  · ext y
    rw [mem_discrepancy_of_isEmpty_index, Set.mem_singleton_iff]
    cases y with
    | none =>
      exact ⟨fun _ => rfl, fun _ ⟨x, hx⟩ => by cases hx⟩
    | some b =>
      exact ⟨fun h => False.elim (h ⟨b, rfl⟩), fun h => by cases h⟩
  · intro hpres
    have hsurj := (preservesInter_of_isEmpty_index_iff_surjective
      (some : Bool → Option Bool) (PEmpty.elim : PEmpty.{w + 1} → Set Bool)).mp hpres
    rcases hsurj none with ⟨b, hb⟩
    cases hb

/-! ## Section 4: Saturation (Requirements 4 and 5) -/

theorem saturated_iff_fiber_closed {X : Type u} {Y : Type v} (q : X → Y) (S : Set X) :
    Saturated q S ↔ ∀ ⦃x x' : X⦄, q x = q x' → x ∈ S → x' ∈ S := by
  constructor
  · intro hsat x x' hq hx
    have hmem : x' ∈ q ⁻¹' (q '' S) := ⟨x, hx, hq⟩
    rw [hsat] at hmem
    exact hmem
  · intro hclosed
    apply Set.Subset.antisymm
    · rintro x' ⟨x, hx, hq⟩
      exact hclosed hq hx
    · intro x hx
      exact ⟨x, hx, rfl⟩

/-- Requirement 4 (nonempty family): saturation of every `A_i` suffices for
    intersection preservation (constructive). -/
theorem preservesInter_of_saturated_nonempty {X : Type u} {Y : Type v} {ι : Sort k}
    [Nonempty ι] {q : X → Y} {A : ι → Set X}
    (hsat : ∀ i : ι, Saturated q (A i)) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases ‹Nonempty ι› with ⟨i₀⟩
  rcases hy i₀ with ⟨x₀, _, rfl⟩
  refine ⟨x₀, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  have hpre : x₀ ∈ q ⁻¹' (q '' A i) := hy i
  rw [hsat i] at hpre
  exact hpre

/-- Strengthened Requirement 4: saturation of all `A_i` except one index `i₀`
    already suffices (constructive given decidable index equality). -/
theorem preservesInter_of_all_but_one_saturated {X : Type u} {Y : Type v} {ι : Type w}
    [DecidableEq ι] {q : X → Y} {A : ι → Set X} (i₀ : ι)
    (hsat : ∀ i : ι, i ≠ i₀ → Saturated q (A i)) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hy i₀ with ⟨x₀, hx₀, rfl⟩
  refine ⟨x₀, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  by_cases hi : i = i₀
  · rw [hi]
    exact hx₀
  · have hpre : x₀ ∈ q ⁻¹' (q '' A i) := hy i
    rw [hsat i hi] at hpre
    exact hpre

/-- Requirement 4 (surjective map, arbitrary possibly empty family): saturation of
    every `A_i` suffices even when `ι` is empty (constructive). -/
theorem preservesInter_of_saturated_surjective {X : Type u} {Y : Type v} {ι : Sort k}
    {q : X → Y} (hsurj : Function.Surjective q) {A : ι → Set X}
    (hsat : ∀ i : ι, Saturated q (A i)) :
    PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hsurj y with ⟨x₀, rfl⟩
  refine ⟨x₀, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro i
  have hpre : x₀ ∈ q ⁻¹' (q '' A i) := hy i
  rw [hsat i] at hpre
  exact hpre

/-- Boundary counterexample for Requirement 4: when `ι` is empty and `q` is not
    surjective, vacuous saturation does NOT imply intersection preservation. -/
theorem saturated_not_sufficient_empty_index_nonSurjective :
    let q : Empty → Unit := Empty.elim
    let A : Empty → Set Empty := Empty.elim
    (∀ i : Empty, Saturated q (A i)) ∧
      discrepancy q A = {()} ∧
      ¬ PreservesInter q A := by
  dsimp only
  refine ⟨fun i => Empty.elim i, ?_, ?_⟩
  · ext y
    cases y
    rw [mem_discrepancy_of_isEmpty_index, Set.mem_singleton_iff]
    exact ⟨fun _ => rfl, fun _ ⟨x, _⟩ => Empty.elim x⟩
  · intro hpres
    have hsurj := (preservesInter_of_isEmpty_index_iff_surjective
      (Empty.elim : Empty → Unit) (Empty.elim : Empty → Set Empty)).mp hpres
    rcases hsurj () with ⟨x, _⟩
    exact Empty.elim x

/-! ## Section 5: Refinement and restoration of concealed incompatibility (Requirements 6 and 7) -/

theorem refines_of_comp {X : Type u} {Y : Type v} {Z : Type w}
    (q : X → Y) (r : Y → Z) :
    Refines q (r ∘ q) := by
  intro x x' h
  exact congrArg r h

/-- Under a nonempty indexing family, if a coarser observation `q₂` already exposes
    incompatibility, every refinement `q₁` also exposes it (constructive). -/
theorem refines_preserves_exposed_incompatibility
    {X : Type u} {Y₁ : Type v} {Y₂ : Type w} {ι : Sort k} [Nonempty ι]
    {q₁ : X → Y₁} {q₂ : X → Y₂} (href : Refines q₁ q₂) (A : ι → Set X)
    (h₂ : (⋂ i, q₂ '' A i) = ∅) :
    (⋂ i, q₁ '' A i) = ∅ := by
  rw [set_eq_empty_iff] at h₂ ⊢
  intro y₁ hy₁
  rw [Set.mem_iInter] at hy₁
  rcases ‹Nonempty ι› with ⟨i₀⟩
  rcases hy₁ i₀ with ⟨x₀, _, rfl⟩
  refine h₂ (q₂ x₀) ?_
  rw [Set.mem_iInter]
  intro i
  rcases hy₁ i with ⟨xᵢ, hxᵢ, hq₁⟩
  exact ⟨xᵢ, hxᵢ, href hq₁⟩

/-- Counterexample showing `[Nonempty ι]` is necessary in `refines_preserves_exposed_incompatibility`
    when no mediating map `Y₁ → Y₂` is supplied. -/
theorem refines_empty_index_counterexample :
    let q₁ : Empty → Unit := Empty.elim
    let q₂ : Empty → Empty := Empty.elim
    let A : Empty → Set Empty := Empty.elim
    Refines q₁ q₂ ∧ (⋂ i, q₂ '' A i) = ∅ ∧ (⋂ i, q₁ '' A i) = {()} := by
  dsimp only
  refine ⟨fun x => Empty.elim x, ?_, ?_⟩
  · rw [set_eq_empty_iff]
    intro y
    exact Empty.elim y
  · ext y
    cases y
    rw [Set.mem_iInter, Set.mem_singleton_iff]
    exact ⟨fun _ => rfl, fun _ i => Empty.elim i⟩

/-- With an explicit coarsening map `r : Y → Z`, incompatibility exposed by `r ∘ q`
    is exposed by `q` for arbitrary `ι`, including empty `ι` (constructive). -/
theorem comp_preserves_exposed_incompatibility
    {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X)
    (h : (⋂ i, (r ∘ q) '' A i) = ∅) :
    (⋂ i, q '' A i) = ∅ := by
  rw [set_eq_empty_iff] at h ⊢
  intro y hy
  rw [Set.mem_iInter] at hy
  refine h (r y) ?_
  rw [Set.mem_iInter]
  intro i
  rcases hy i with ⟨x, hx, hqx⟩
  exact ⟨x, hx, congrArg r hqx⟩

/-- When `A` is genuinely incompatible, `q` exposes the incompatibility iff `Δ(q, A) = ∅`
    (constructive). -/
theorem exposes_incompatibility_iff_discrepancy_eq_empty
    {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) {A : ι → Set X} (hincomp : (⋂ i, A i) = ∅) :
    (⋂ i, q '' A i) = ∅ ↔ discrepancy q A = ∅ := by
  have himg : q '' (⋂ i, A i) = ∅ := by
    rw [hincomp, set_eq_empty_iff]
    rintro y ⟨x, hx, _⟩
    exact hx
  constructor
  · intro h
    rw [set_eq_empty_iff]
    rintro y ⟨hy, _⟩
    exact (set_eq_empty_iff.mp h) y hy
  · intro h
    rw [set_eq_empty_iff]
    intro y hy
    refine (set_eq_empty_iff.mp h) y ⟨hy, ?_⟩
    rw [himg]
    exact fun hx => hx

/-- Exact fiber criterion for exposing genuine incompatibility (constructive). -/
theorem exposes_incompatibility_iff_no_common_fiber
    {X : Type u} {Y : Type v} {ι : Sort k}
    (q : X → Y) {A : ι → Set X} (hincomp : (⋂ i, A i) = ∅) :
    (⋂ i, q '' A i) = ∅ ↔ ∀ y : Y, ¬ ∀ i : ι, (fiber q y ∩ A i).Nonempty := by
  rw [exposes_incompatibility_iff_discrepancy_eq_empty q hincomp, set_eq_empty_iff]
  constructor
  · intro h y hmeet
    refine h y ((mem_discrepancy_iff_fiber q A y).mpr ⟨hmeet, ?_⟩)
    rw [hincomp, set_eq_empty_iff]
    rintro x ⟨_, hx⟩
    exact hx
  · intro h y hy
    exact h y ((mem_discrepancy_iff_fiber q A y).mp hy).1

/-- Exact criterion for restoring concealed incompatibility by adjoining a second
    observable `m : X → M` to `q₂ : X → Y` (constructive). -/
theorem pair_refinement_exposes_incompatibility_iff
    {X : Type u} {Y : Type v} {M : Type w} {ι : Sort k}
    (q₂ : X → Y) (m : X → M) {A : ι → Set X} (hincomp : (⋂ i, A i) = ∅) :
    (⋂ i, (fun x => (q₂ x, m x)) '' A i) = ∅ ↔
      ∀ (y : Y) (m₀ : M), ¬ ∀ i : ι, ((fiber q₂ y ∩ fiber m m₀) ∩ A i).Nonempty := by
  rw [exposes_incompatibility_iff_no_common_fiber (fun x => (q₂ x, m x)) hincomp]
  constructor
  · intro h y m₀ hmeet
    refine h (y, m₀) fun i => ?_
    rcases hmeet i with ⟨x, ⟨hxq, hxm⟩, hxA⟩
    exact ⟨x, Prod.ext hxq hxm, hxA⟩
  · intro h ⟨y, m₀⟩ hmeet
    refine h y m₀ fun i => ?_
    rcases hmeet i with ⟨x, hpair, hxA⟩
    exact ⟨x, ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩, hxA⟩

/-! ## Section 6: Composition of discrepancies under successive quotients (Requirement 8) -/

/-- First inclusion in the three-stage chain: `(r ∘ q)(⋂ A_i) ⊆ r(⋂ q(A_i))`. -/
theorem image_comp_iInter_subset_mid {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (r ∘ q) '' (⋂ i, A i) ⊆ r '' (⋂ i, q '' A i) := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨q x, image_iInter_subset q A ⟨x, hx, rfl⟩, rfl⟩

/-- Second inclusion in the three-stage chain: `r(⋂ q(A_i)) ⊆ ⋂ (r ∘ q)(A_i)`. -/
theorem mid_subset_iInter_comp {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    r '' (⋂ i, q '' A i) ⊆ ⋂ i, (r ∘ q) '' A i := by
  rintro z ⟨y, hy, rfl⟩
  rw [Set.mem_iInter] at hy ⊢
  intro i
  rcases hy i with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- Exact form of the surviving first-stage discrepancy (constructive):
    `r(Δ(q, A)) \ (r ∘ q)(⋂ A_i) = r(⋂ q(A_i)) \ (r ∘ q)(⋂ A_i)`. -/
theorem surviving_discrepancy_eq {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (r '' discrepancy q A) \ ((r ∘ q) '' (⋂ i, A i)) =
      (r '' (⋂ i, q '' A i)) \ ((r ∘ q) '' (⋂ i, A i)) := by
  ext z
  constructor
  · rintro ⟨⟨y, ⟨hy_inter, _⟩, rfl⟩, hnot⟩
    exact ⟨⟨y, hy_inter, rfl⟩, hnot⟩
  · rintro ⟨⟨y, hy_inter, rfl⟩, hnot⟩
    refine ⟨⟨y, ⟨hy_inter, ?_⟩, rfl⟩, hnot⟩
    rintro ⟨x, hxA, hqx⟩
    exact hnot ⟨x, hxA, congrArg r hqx⟩

/-- Constructive exact identity isolating the discrepancy newly created by `r`:
    `Δ(r ∘ q, A) \ r(Δ(q, A)) = Δ(r, q(A))`. -/
theorem additional_discrepancy_eq {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    discrepancy (r ∘ q) A \ (r '' discrepancy q A) =
      discrepancy r (fun i => q '' A i) := by
  ext z
  constructor
  · rintro ⟨⟨hz_inter, hz_not_comp⟩, hz_not_img⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_iInter] at hz_inter ⊢
      intro i
      rcases hz_inter i with ⟨x, hx, rfl⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, hy_inter, rfl⟩
      refine hz_not_img ⟨y, ⟨hy_inter, ?_⟩, rfl⟩
      rintro ⟨x, hxA, hqx⟩
      exact hz_not_comp ⟨x, hxA, congrArg r hqx⟩
  · rintro ⟨hz_inter, hz_not_mid⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_iInter] at hz_inter ⊢
      intro i
      rcases hz_inter i with ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro hcomp
      exact hz_not_mid (image_comp_iInter_subset_mid q r A hcomp)
    · rintro ⟨y, ⟨hy_inter, _⟩, rfl⟩
      exact hz_not_mid ⟨y, hy_inter, rfl⟩

/-- The surviving first-stage discrepancy and the newly created second-stage discrepancy
    are always disjoint (constructive). -/
theorem discrepancy_comp_disjoint {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    Disjoint ((r '' discrepancy q A) \ ((r ∘ q) '' (⋂ i, A i)))
      (discrepancy r (fun i => q '' A i)) := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨y, ⟨hy_inter, _⟩, rfl⟩, _⟩ ⟨_, hnot_mid⟩
  exact hnot_mid ⟨y, hy_inter, rfl⟩

/-- Exact disjoint decomposition of `Δ(r ∘ q, A)` (uses explicit `Classical.em`). -/
theorem discrepancy_comp_eq_union {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    discrepancy (r ∘ q) A =
      ((r '' discrepancy q A) \ ((r ∘ q) '' (⋂ i, A i))) ∪
        discrepancy r (fun i => q '' A i) := by
  ext z
  constructor
  · rintro ⟨hz_inter, hz_not_comp⟩
    rcases Classical.em (z ∈ r '' (⋂ i, q '' A i)) with hz_mid | hz_not_mid
    · left
      rw [surviving_discrepancy_eq]
      exact ⟨hz_mid, hz_not_comp⟩
    · right
      refine ⟨?_, hz_not_mid⟩
      rw [Set.mem_iInter] at hz_inter ⊢
      intro i
      rcases hz_inter i with ⟨x, hx, rfl⟩
      exact ⟨q x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro (⟨⟨y, ⟨hy_inter, _⟩, rfl⟩, hz_not_comp⟩ | ⟨hz_inter, hz_not_mid⟩)
    · exact ⟨mid_subset_iInter_comp q r A ⟨y, hy_inter, rfl⟩, hz_not_comp⟩
    · refine ⟨?_, fun hcomp => hz_not_mid (image_comp_iInter_subset_mid q r A hcomp)⟩
      rw [Set.mem_iInter] at hz_inter ⊢
      intro i
      rcases hz_inter i with ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- Set-level subadditivity upper bound: `Δ(r ∘ q, A) ⊆ r(Δ(q, A)) ∪ Δ(r, q(A))`. -/
theorem discrepancy_comp_subset {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    discrepancy (r ∘ q) A ⊆
      (r '' discrepancy q A) ∪ discrepancy r (fun i => q '' A i) := by
  rw [discrepancy_comp_eq_union q r A]
  rintro z (⟨hz, _⟩ | hz)
  · exact Or.inl hz
  · exact Or.inr hz

/-- Requirement 8 (set level): `r` introduces discrepancy beyond `r(Δ(q, A))` iff
    `Δ(r, q(A))` is nonempty (constructive). -/
theorem second_quotient_adds_discrepancy_iff {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (discrepancy (r ∘ q) A \ (r '' discrepancy q A)).Nonempty ↔
      (discrepancy r (fun i => q '' A i)).Nonempty := by
  rw [additional_discrepancy_eq q r A]

/-- Requirement 8 (fiber level on `Y`): `r` introduces additional discrepancy iff some
    `r`-fiber meets every projected set `q(A_i)` yet misses `⋂ i, q(A_i)` (constructive). -/
theorem second_quotient_adds_discrepancy_iff_fiber
    {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (discrepancy (r ∘ q) A \ (r '' discrepancy q A)).Nonempty ↔
      ∃ z : Z, (∀ i : ι, (fiber r z ∩ q '' A i).Nonempty) ∧
        (fiber r z ∩ (⋂ i, q '' A i)) = ∅ := by
  rw [second_quotient_adds_discrepancy_iff, discrepancy_nonempty_iff_fiber]

/-- Requirement 8 (source-fiber form on `X` and `Y`): `r` introduces additional discrepancy
    iff some `(r ∘ q)`-fiber meets every `A_i`, yet no `q`-fiber inside the corresponding
    `r`-fiber meets every `A_i` (constructive). -/
theorem second_quotient_adds_discrepancy_iff_source_fibers
    {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (discrepancy (r ∘ q) A \ (r '' discrepancy q A)).Nonempty ↔
      ∃ z : Z, (∀ i : ι, (fiber (r ∘ q) z ∩ A i).Nonempty) ∧
        ∀ y : Y, y ∈ fiber r z → ¬ ∀ i : ι, (fiber q y ∩ A i).Nonempty := by
  rw [second_quotient_adds_discrepancy_iff_fiber]
  constructor
  · rintro ⟨z, hmeet, hdisj⟩
    refine ⟨z, fun i => ?_, fun y hy hqmeet => ?_⟩
    · rcases hmeet i with ⟨y, hry, ⟨x, hxA, rfl⟩⟩
      exact ⟨x, hry, hxA⟩
    · refine (set_eq_empty_iff.mp hdisj) y ⟨hy, ?_⟩
      rw [Set.mem_iInter]
      intro i
      rcases hqmeet i with ⟨x, hqx, hxA⟩
      exact ⟨x, hxA, hqx⟩
  · rintro ⟨z, hmeet, hno⟩
    refine ⟨z, fun i => ?_, ?_⟩
    · rcases hmeet i with ⟨x, hrqx, hxA⟩
      exact ⟨q x, hrqx, ⟨x, hxA, rfl⟩⟩
    · rw [set_eq_empty_iff]
      rintro y ⟨hry, hy_inter⟩
      rw [Set.mem_iInter] at hy_inter
      refine hno y hry fun i => ?_
      rcases hy_inter i with ⟨x, hxA, hqx⟩
      exact ⟨x, hqx, hxA⟩

/-- Exact characterization of discrepancy preservation without creation or absorption:
    `Δ(r ∘ q, A) = r(Δ(q, A))` iff `Δ(r, q(A)) = ∅` and `r(Δ(q, A))` does not collide
    with `(r ∘ q)(⋂ A_i)`. -/
theorem discrepancy_comp_eq_image_iff {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    discrepancy (r ∘ q) A = r '' discrepancy q A ↔
      discrepancy r (fun i => q '' A i) = ∅ ∧
        Disjoint (r '' discrepancy q A) ((r ∘ q) '' (⋂ i, A i)) := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · rw [← additional_discrepancy_eq q r A, heq, set_eq_empty_iff]
      rintro z ⟨hz, hnot⟩
      exact hnot hz
    · rw [Set.disjoint_left]
      intro z hz_img hz_comp
      rw [← heq] at hz_img
      exact hz_img.2 hz_comp
  · rintro ⟨hnew, hdisj⟩
    rw [discrepancy_comp_eq_union q r A, hnew]
    ext z
    constructor
    · rintro (⟨hz, _⟩ | hz)
      · exact hz
      · exact False.elim hz
    · intro hz
      exact Or.inl ⟨hz, Set.disjoint_left.mp hdisj hz⟩

/-- Special case: when the first quotient preserves `⋂ A_i`, the composite discrepancy
    equals the second-stage discrepancy (constructive). -/
theorem discrepancy_comp_of_first_preserves {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    {q : X → Y} (r : Y → Z) {A : ι → Set X} (hq : PreservesInter q A) :
    discrepancy (r ∘ q) A = discrepancy r (fun i => q '' A i) := by
  have h1 : discrepancy q A = ∅ := discrepancy_eq_empty_of_preservesInter hq
  rw [← additional_discrepancy_eq q r A]
  ext z
  constructor
  · intro hz
    refine ⟨hz, ?_⟩
    rintro ⟨y, hy, _⟩
    exact (set_eq_empty_iff.mp h1) y hy
  · intro hz
    exact hz.1

/-- Special case: when `r` is injective and `ι` is nonempty, `r` neither creates nor
    absorbs discrepancy (constructive). -/
theorem discrepancy_comp_of_second_injective {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    [Nonempty ι] (q : X → Y) {r : Y → Z} (hr : Function.Injective r) (A : ι → Set X) :
    discrepancy (r ∘ q) A = r '' discrepancy q A := by
  ext z
  constructor
  · rintro ⟨hz_inter, hz_not_comp⟩
    rw [Set.mem_iInter] at hz_inter
    rcases ‹Nonempty ι› with ⟨i₀⟩
    rcases hz_inter i₀ with ⟨x₀, _, rfl⟩
    refine ⟨q x₀, ⟨?_, ?_⟩, rfl⟩
    · rw [Set.mem_iInter]
      intro i
      rcases hz_inter i with ⟨xᵢ, hxᵢ, hreq⟩
      exact ⟨xᵢ, hxᵢ, hr hreq⟩
    · rintro ⟨x, hxA, hqx⟩
      exact hz_not_comp ⟨x, hxA, congrArg r hqx⟩
  · rintro ⟨y, ⟨hy_inter, hy_not⟩, rfl⟩
    refine ⟨mid_subset_iInter_comp q r A ⟨y, hy_inter, rfl⟩, ?_⟩
    rintro ⟨x, hxA, hrqx⟩
    exact hy_not ⟨x, hxA, hr hrqx⟩

/-! ## Section 7: Finite cardinality subadditivity and exact additivity conditions -/

section FiniteCardinality

open Classical

private theorem toFinset_image_eq {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (f : α → β) (s : Set α) :
    (f '' s).toFinset = s.toFinset.image f := by
  ext y
  simp only [Set.mem_toFinset, Finset.mem_image, Set.mem_image]

private theorem toFinset_union_eq {α : Type u} [Fintype α] (s t : Set α) :
    (s ∪ t).toFinset = s.toFinset ∪ t.toFinset := by
  ext x
  simp only [Set.mem_toFinset, Finset.mem_union, Set.mem_union]

private theorem toFinset_subset_of_subset {α : Type u} [Fintype α] {s t : Set α}
    (h : s ⊆ t) : s.toFinset ⊆ t.toFinset := by
  intro x hx
  exact Set.mem_toFinset.mpr (h (Set.mem_toFinset.mp hx))

/-- Finite subadditivity bound: `|Δ(r ∘ q, A)| ≤ |Δ(q, A)| + |Δ(r, q(A))|`. -/
theorem card_discrepancy_comp_le {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    [Fintype Y] [Fintype Z] (q : X → Y) (r : Y → Z) (A : ι → Set X) :
    (discrepancy (r ∘ q) A).toFinset.card ≤
      (discrepancy q A).toFinset.card + (discrepancy r (fun i => q '' A i)).toFinset.card := by
  have hsub : (discrepancy (r ∘ q) A).toFinset ⊆
      (r '' discrepancy q A).toFinset ∪ (discrepancy r (fun i => q '' A i)).toFinset := by
    intro z hz
    have := discrepancy_comp_subset q r A (Set.mem_toFinset.mp hz)
    simpa only [Finset.mem_union, Set.mem_toFinset, Set.mem_union] using this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (r '' discrepancy q A).toFinset
    (discrepancy r (fun i => q '' A i)).toFinset
  have h3 : (r '' discrepancy q A).toFinset.card ≤ (discrepancy q A).toFinset.card := by
    rw [toFinset_image_eq]
    exact Finset.card_image_le
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.add_le_add_right h3 _))

/-- Exact cardinality additivity holds when `r` is injective on `Δ(q, A)` and
    does not absorb `Δ(q, A)` into `(r ∘ q)(⋂ A_i)`. -/
theorem card_discrepancy_comp_eq_add {X : Type u} {Y : Type v} {Z : Type w} {ι : Sort k}
    [Fintype Y] [Fintype Z] (q : X → Y) (r : Y → Z) (A : ι → Set X)
    (hinj : Set.InjOn r (discrepancy q A))
    (hnoabs : Disjoint (r '' discrepancy q A) ((r ∘ q) '' (⋂ i, A i))) :
    (discrepancy (r ∘ q) A).toFinset.card =
      (discrepancy q A).toFinset.card + (discrepancy r (fun i => q '' A i)).toFinset.card := by
  have hsurv : (r '' discrepancy q A) \ ((r ∘ q) '' (⋂ i, A i)) = r '' discrepancy q A := by
    ext z
    exact ⟨fun h => h.1, fun hz => ⟨hz, Set.disjoint_left.mp hnoabs hz⟩⟩
  have hunion : discrepancy (r ∘ q) A =
      (r '' discrepancy q A) ∪ discrepancy r (fun i => q '' A i) := by
    rw [discrepancy_comp_eq_union q r A, hsurv]
  have hdisj_set : Disjoint (r '' discrepancy q A) (discrepancy r (fun i => q '' A i)) := by
    have hd := discrepancy_comp_disjoint q r A
    rw [hsurv] at hd
    exact hd
  have hdisj_fin : Disjoint (r '' discrepancy q A).toFinset
      (discrepancy r (fun i => q '' A i)).toFinset := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact Set.disjoint_left.mp hdisj_set (Set.mem_toFinset.mp hz1) (Set.mem_toFinset.mp hz2)
  have himg_card : (r '' discrepancy q A).toFinset.card = (discrepancy q A).toFinset.card := by
    rw [toFinset_image_eq]
    apply Finset.card_image_of_injOn
    intro y₁ hy₁ y₂ hy₂ hreq
    exact hinj (Set.mem_toFinset.mp hy₁) (Set.mem_toFinset.mp hy₂) hreq
  have hfin : (discrepancy (r ∘ q) A).toFinset =
      (r '' discrepancy q A).toFinset ∪ (discrepancy r (fun i => q '' A i)).toFinset := by
    ext z
    simp only [Finset.mem_union, Set.mem_toFinset, hunion, Set.mem_union]
  rw [hfin, Finset.card_union_of_disjoint hdisj_fin, himg_card]

end FiniteCardinality

/-! ## Section 8: Explicit finite witnesses and countermodels -/

private theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | n + 3, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 3 n) hn)

private theorem fin4_cases (x : Fin 4) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨ x = ⟨3, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 4 n) hn)

private theorem fin5_cases (x : Fin 5) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ ∨
      x = ⟨3, by decide⟩ ∨ x = ⟨4, by decide⟩ := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | n + 5, hn => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 5 n) hn)

/- Requirement 5 countermodel: a surjective non-injective map preserves a binary
    intersection while neither subset in the family is saturated. -/
namespace CountermodelSaturationNotNecessary

def e0 : Fin 3 := ⟨0, by decide⟩
def e1 : Fin 3 := ⟨1, by decide⟩
def e2 : Fin 3 := ⟨2, by decide⟩

def q (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | _ => false

def A : Bool → Set (Fin 3)
  | true => {e0, e1}
  | false => {e1}

theorem q_surjective : Function.Surjective q := by
  intro b
  cases b with
  | true => exact ⟨e0, rfl⟩
  | false => exact ⟨e1, rfl⟩

theorem q_not_injective : ¬ Function.Injective q := by
  intro hinj
  have h : e1 = e2 := hinj (show q e1 = q e2 from rfl)
  exact absurd h (by decide)

theorem not_saturated_true : ¬ Saturated q (A true) := by
  intro hsat
  have h2 : e2 ∈ q ⁻¹' (q '' A true) := ⟨e1, Or.inr rfl, rfl⟩
  rw [hsat] at h2
  rcases h2 with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem not_saturated_false : ¬ Saturated q (A false) := by
  intro hsat
  have h2 : e2 ∈ q ⁻¹' (q '' A false) := ⟨e1, rfl, rfl⟩
  rw [hsat] at h2
  exact absurd (show e2 = e1 from h2) (by decide)

theorem preserves_inter : PreservesInter q A := by
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hy false with ⟨x, hx, rfl⟩
  have hxeq : x = e1 := hx
  rw [hxeq]
  refine ⟨e1, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro b
  cases b with
  | true => exact Or.inr rfl
  | false => exact rfl

end CountermodelSaturationNotNecessary

/- Requirement 6 witness: a quotient map conceals genuine incompatibility. -/
namespace CountermodelConcealedIncompatibility

def e0 : Fin 3 := ⟨0, by decide⟩
def e1 : Fin 3 := ⟨1, by decide⟩
def e2 : Fin 3 := ⟨2, by decide⟩

def q (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | _ => false

def A : Bool → Set (Fin 3)
  | true => {e1}
  | false => {e2}

theorem genuinely_incompatible : (⋂ b, A b) = ∅ := by
  rw [set_eq_empty_iff]
  intro x hx
  rw [Set.mem_iInter] at hx
  have h1 : x = e1 := hx true
  have h2 : x = e2 := hx false
  exact absurd (h1.symm.trans h2) (by decide)

theorem conceals : ConcealsIncompatibility q A := by
  refine ⟨genuinely_incompatible, ⟨false, ?_⟩⟩
  rw [Set.mem_iInter]
  intro b
  cases b with
  | true => exact ⟨e1, rfl, rfl⟩
  | false => exact ⟨e2, rfl, rfl⟩

theorem discrepancy_eq : discrepancy q A = {false} := by
  ext y
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  cases y with
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
    · cases b with
      | true => exact ⟨e1, rfl, rfl⟩
      | false => exact ⟨e2, rfl, rfl⟩
    · rw [genuinely_incompatible, set_eq_empty_iff]
      rintro x ⟨_, hx⟩
      exact hx
  | true =>
    refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
    rcases h.1 true with ⟨x, hqx, hxA⟩
    have hx1 : x = e1 := hxA
    rw [hx1] at hqx
    exact Bool.noConfusion hqx

end CountermodelConcealedIncompatibility

/- Requirement 7 witness: a non-injective refinement `q₁` restores incompatibility
    that was concealed by the coarser map `q₂ = r ∘ q₁`. -/
namespace CountermodelRefinementRestores

def x0 : Fin 4 := ⟨0, by decide⟩
def x1 : Fin 4 := ⟨1, by decide⟩
def x2 : Fin 4 := ⟨2, by decide⟩
def x3 : Fin 4 := ⟨3, by decide⟩

def y0 : Fin 3 := ⟨0, by decide⟩
def y1 : Fin 3 := ⟨1, by decide⟩
def y2 : Fin 3 := ⟨2, by decide⟩

def q₁ (x : Fin 4) : Fin 3 :=
  match x.val with
  | 0 => y0
  | 1 => y0
  | 2 => y1
  | _ => y2

def r (y : Fin 3) : Bool :=
  match y.val with
  | 0 => false
  | _ => true

def q₂ : Fin 4 → Bool := r ∘ q₁

def A : Bool → Set (Fin 4)
  | true => {x2}
  | false => {x3}

theorem q₁_refines_q₂ : Refines q₁ q₂ :=
  refines_of_comp q₁ r

theorem q₁_not_injective : ¬ Function.Injective q₁ := by
  intro hinj
  exact absurd (hinj (show q₁ x0 = q₁ x1 from rfl)) (by decide)

theorem genuinely_incompatible : (⋂ b, A b) = ∅ := by
  rw [set_eq_empty_iff]
  intro x hx
  rw [Set.mem_iInter] at hx
  have h1 : x = x2 := hx true
  have h2 : x = x3 := hx false
  exact absurd (h1.symm.trans h2) (by decide)

theorem q₂_conceals : ConcealsIncompatibility q₂ A := by
  refine ⟨genuinely_incompatible, ⟨true, ?_⟩⟩
  rw [Set.mem_iInter]
  intro b
  cases b with
  | true => exact ⟨x2, rfl, rfl⟩
  | false => exact ⟨x3, rfl, rfl⟩

theorem q₁_restores : (⋂ b, q₁ '' A b) = ∅ := by
  rw [set_eq_empty_iff]
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hy true with ⟨a, ha, hqa⟩
  rcases hy false with ⟨b, hb, hqb⟩
  have ha' : a = x2 := ha
  have hb' : b = x3 := hb
  rw [ha'] at hqa
  rw [hb'] at hqb
  exact absurd (hqa.trans hqb.symm) (by decide)

end CountermodelRefinementRestores

/- Countermodel against monotonicity under further quotienting (absorption):
    `Δ(q, A) = {false}` (card 1), yet `Δ(r ∘ q, A) = ∅` (card 0) and
    `r(Δ(q, A)) = {()} ⊈ Δ(r ∘ q, A)`. -/
namespace CountermodelAbsorption

def e0 : Fin 3 := ⟨0, by decide⟩
def e1 : Fin 3 := ⟨1, by decide⟩
def e2 : Fin 3 := ⟨2, by decide⟩

def q (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | _ => false

def r (_ : Bool) : Unit := ()

def A : Bool → Set (Fin 3)
  | true => {e0, e1}
  | false => {e0, e2}

theorem iInter_A : (⋂ b, A b) = {e0} := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases hx true with h1 | h1
    · exact h1
    · rcases hx false with h2 | h2
      · exact h2
      · exact False.elim (absurd (h1.symm.trans h2) (by decide))
  · rintro rfl b
    cases b <;> exact Or.inl rfl

theorem disc_q : discrepancy q A = {false} := by
  ext y
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  cases y with
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
    · cases b with
      | true => exact ⟨e1, rfl, Or.inr rfl⟩
      | false => exact ⟨e2, rfl, Or.inr rfl⟩
    · rw [iInter_A, set_eq_empty_iff]
      rintro x ⟨hqx, hx0⟩
      have hx' : x = e0 := hx0
      rw [hx'] at hqx
      exact Bool.noConfusion hqx
  | true =>
    refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
    have h0 : e0 ∈ fiber q true ∩ (⋂ b, A b) := ⟨rfl, by rw [iInter_A]; exact rfl⟩
    exact False.elim ((set_eq_empty_iff.mp h.2) e0 h0)

theorem disc_comp_empty : discrepancy (r ∘ q) A = ∅ := by
  rw [set_eq_empty_iff]
  rintro ⟨⟩ ⟨_, hnot⟩
  exact hnot ⟨e0, by rw [iInter_A]; exact rfl, rfl⟩

theorem image_not_subset_comp : ¬ (r '' discrepancy q A ⊆ discrepancy (r ∘ q) A) := by
  intro hsub
  have hmem : () ∈ r '' discrepancy q A := ⟨false, by rw [disc_q]; exact rfl, rfl⟩
  have hbad := hsub hmem
  rw [disc_comp_empty] at hbad
  exact hbad

section Card
open Classical
theorem card_strictly_decreases :
    (discrepancy (r ∘ q) A).toFinset.card < (discrepancy q A).toFinset.card := by
  have h1 : (discrepancy (r ∘ q) A).toFinset = ∅ := by
    ext z; simp only [Set.mem_toFinset, disc_comp_empty]; exact ⟨False.elim, fun h => by cases h⟩
  have h2 : (discrepancy q A).toFinset = {false} := by
    ext b; simp only [Set.mem_toFinset, disc_q, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [h1, h2]
  decide
end Card

end CountermodelAbsorption

/- Countermodel against cardinality additivity via merging:
    `Δ(q, A) = Set.univ` (card 2), `Δ(r, q(A)) = ∅` (card 0), `Δ(r ∘ q, A) = {()}` (card 1),
    so `|Δ(r ∘ q, A)| = 1 < 2 + 0` even though `Δ(r ∘ q, A) = r(Δ(q, A))`. -/
namespace CountermodelMerging

def x0 : Fin 4 := ⟨0, by decide⟩
def x1 : Fin 4 := ⟨1, by decide⟩
def x2 : Fin 4 := ⟨2, by decide⟩
def x3 : Fin 4 := ⟨3, by decide⟩

def q (x : Fin 4) : Bool :=
  match x.val with
  | 0 => false
  | 1 => false
  | _ => true

def r (_ : Bool) : Unit := ()

def A : Bool → Set (Fin 4)
  | true => {x0, x2}
  | false => {x1, x3}

theorem iInter_A : (⋂ b, A b) = ∅ := by
  rw [set_eq_empty_iff]
  intro x hx
  rw [Set.mem_iInter] at hx
  rcases hx true with h1 | h1 <;> rcases hx false with h2 | h2
  · exact absurd (h1.symm.trans h2) (by decide)
  · exact absurd (h1.symm.trans h2) (by decide)
  · exact absurd (h1.symm.trans h2) (by decide)
  · exact absurd (h1.symm.trans h2) (by decide)

theorem disc_q : discrepancy q A = Set.univ := by
  ext y
  rw [mem_discrepancy_iff_fiber]
  refine ⟨fun _ => trivial, fun _ => ⟨fun b => ?_, ?_⟩⟩
  · cases y with
    | false =>
      cases b with
      | true => exact ⟨x0, rfl, Or.inl rfl⟩
      | false => exact ⟨x1, rfl, Or.inl rfl⟩
    | true =>
      cases b with
      | true => exact ⟨x2, rfl, Or.inr rfl⟩
      | false => exact ⟨x3, rfl, Or.inr rfl⟩
  · rw [iInter_A, set_eq_empty_iff]
    rintro x ⟨_, hx⟩
    exact hx

theorem disc_r_empty : discrepancy r (fun b => q '' A b) = ∅ := by
  rw [set_eq_empty_iff]
  rintro ⟨⟩ ⟨_, hnot⟩
  refine hnot ⟨false, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro b
  cases b with
  | true => exact ⟨x0, Or.inl rfl, rfl⟩
  | false => exact ⟨x1, Or.inl rfl, rfl⟩

theorem disc_comp : discrepancy (r ∘ q) A = {()} := by
  ext z
  cases z
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
  · cases b with
    | true => exact ⟨x0, rfl, Or.inl rfl⟩
    | false => exact ⟨x1, rfl, Or.inl rfl⟩
  · rw [iInter_A, set_eq_empty_iff]
    rintro x ⟨_, hx⟩
    exact hx

theorem comp_eq_image : discrepancy (r ∘ q) A = r '' discrepancy q A := by
  rw [disc_comp, disc_q]
  ext z
  cases z
  exact ⟨fun _ => ⟨false, trivial, rfl⟩, fun _ => rfl⟩

section Card
open Classical
theorem card_strictly_subadditive :
    (discrepancy (r ∘ q) A).toFinset.card <
      (discrepancy q A).toFinset.card + (discrepancy r (fun b => q '' A b)).toFinset.card := by
  have hc : (discrepancy (r ∘ q) A).toFinset = {()} := by
    ext z; simp only [Set.mem_toFinset, disc_comp, Set.mem_singleton_iff, Finset.mem_singleton]
  have hq : (discrepancy q A).toFinset = Finset.univ := by
    ext b; simp only [Set.mem_toFinset, disc_q, Set.mem_univ, Finset.mem_univ]
  have hr : (discrepancy r (fun b => q '' A b)).toFinset = ∅ := by
    ext z; simp only [Set.mem_toFinset, disc_r_empty]; exact ⟨False.elim, fun h => by cases h⟩
  rw [hc, hq, hr]
  decide
end Card

end CountermodelMerging

/- Countermodel with simultaneous absorption and creation:
    `Δ(q, A) = {y1}` (card 1), `Δ(r, q(A)) = {false}` (card 1), and
    `Δ(r ∘ q, A) = {false}` (card 1 < 1 + 1), where the first discrepancy is absorbed
    into a genuine witness while the second quotient creates a disjoint new discrepancy. -/
namespace CountermodelAbsorptionAndCreation

def x0 : Fin 5 := ⟨0, by decide⟩
def x1 : Fin 5 := ⟨1, by decide⟩
def x2 : Fin 5 := ⟨2, by decide⟩
def x3 : Fin 5 := ⟨3, by decide⟩
def x4 : Fin 5 := ⟨4, by decide⟩

def y0 : Fin 4 := ⟨0, by decide⟩
def y1 : Fin 4 := ⟨1, by decide⟩
def y2 : Fin 4 := ⟨2, by decide⟩
def y3 : Fin 4 := ⟨3, by decide⟩

def q (x : Fin 5) : Fin 4 :=
  match x.val with
  | 0 => y0
  | 1 => y1
  | 2 => y1
  | 3 => y2
  | _ => y3

def r (y : Fin 4) : Bool :=
  match y.val with
  | 0 => true
  | 1 => true
  | _ => false

def A : Bool → Set (Fin 5)
  | true => {x0, x1, x3}
  | false => {x0, x2, x4}

theorem iInter_A : (⋂ b, A b) = {x0} := by
  ext x
  rw [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hx
    rcases hx true with h1 | h1 | h1
    · exact h1
    · rcases hx false with h2 | h2 | h2
      · exact h2
      · exact False.elim (absurd (h1.symm.trans h2) (by decide))
      · exact False.elim (absurd (h1.symm.trans h2) (by decide))
    · rcases hx false with h2 | h2 | h2
      · exact h2
      · exact False.elim (absurd (h1.symm.trans h2) (by decide))
      · exact False.elim (absurd (h1.symm.trans h2) (by decide))
  · rintro rfl b
    cases b <;> exact Or.inl rfl

theorem disc_q : discrepancy q A = {y1} := by
  ext y
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  rcases fin4_cases y with rfl | rfl | rfl | rfl
  · constructor
    · intro h
      have h0 : x0 ∈ fiber q y0 ∩ (⋂ b, A b) := ⟨rfl, by rw [iInter_A]; exact rfl⟩
      exact False.elim ((set_eq_empty_iff.mp h.2) x0 h0)
    · intro h; exact absurd h (by decide)
  · refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
    · cases b with
      | true => exact ⟨x1, rfl, Or.inr (Or.inl rfl)⟩
      | false => exact ⟨x2, rfl, Or.inr (Or.inl rfl)⟩
    · rw [iInter_A, set_eq_empty_iff]
      rintro x ⟨hqx, hx0⟩
      have hx' : x = x0 := hx0
      rw [hx'] at hqx
      change q x0 = _ at hqx
      exact absurd hqx (by decide)
  · constructor
    · intro h
      rcases h.1 false with ⟨x, hqx, hxA⟩
      change q x = _ at hqx
      rcases hxA with rfl | rfl | rfl <;> exact absurd hqx (by decide)
    · intro h; exact absurd h (by decide)
  · constructor
    · intro h
      rcases h.1 true with ⟨x, hqx, hxA⟩
      change q x = _ at hqx
      rcases hxA with rfl | rfl | rfl <;> exact absurd hqx (by decide)
    · intro h; exact absurd h (by decide)

theorem disc_r : discrepancy r (fun b => q '' A b) = {false} := by
  ext z
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  cases z with
  | true =>
    constructor
    · intro h
      have hy0 : y0 ∈ fiber r true ∩ (⋂ b, q '' A b) := by
        refine ⟨rfl, ?_⟩
        rw [Set.mem_iInter]
        intro b
        cases b <;> exact ⟨x0, Or.inl rfl, rfl⟩
      exact False.elim ((set_eq_empty_iff.mp h.2) y0 hy0)
    · intro h; exact Bool.noConfusion h
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
    · cases b with
      | true => exact ⟨y2, rfl, ⟨x3, Or.inr (Or.inr rfl), rfl⟩⟩
      | false => exact ⟨y3, rfl, ⟨x4, Or.inr (Or.inr rfl), rfl⟩⟩
    · rw [set_eq_empty_iff]
      rintro y ⟨hry, hy_inter⟩
      rw [Set.mem_iInter] at hy_inter
      rcases fin4_cases y with rfl | rfl | rfl | rfl
      · exact Bool.noConfusion hry
      · exact Bool.noConfusion hry
      · rcases hy_inter false with ⟨x, hxA, hqx⟩
        rcases hxA with rfl | rfl | rfl <;> exact absurd hqx (by decide)
      · rcases hy_inter true with ⟨x, hxA, hqx⟩
        rcases hxA with rfl | rfl | rfl <;> exact absurd hqx (by decide)

theorem disc_comp : discrepancy (r ∘ q) A = {false} := by
  ext z
  rw [mem_discrepancy_iff_fiber, Set.mem_singleton_iff]
  cases z with
  | true =>
    constructor
    · intro h
      have hx : x0 ∈ fiber (r ∘ q) true ∩ (⋂ b, A b) := ⟨rfl, by rw [iInter_A]; exact rfl⟩
      exact False.elim ((set_eq_empty_iff.mp h.2) x0 hx)
    · intro h; exact Bool.noConfusion h
  | false =>
    refine ⟨fun _ => rfl, fun _ => ⟨fun b => ?_, ?_⟩⟩
    · cases b with
      | true => exact ⟨x3, rfl, Or.inr (Or.inr rfl)⟩
      | false => exact ⟨x4, rfl, Or.inr (Or.inr rfl)⟩
    · rw [iInter_A, set_eq_empty_iff]
      rintro x ⟨hrqx, hx0⟩
      have hx' : x = x0 := hx0
      rw [hx'] at hrqx
      exact Bool.noConfusion hrqx

section Card
open Classical
theorem card_strictly_subadditive_both_nonempty :
    (discrepancy q A).toFinset.card = 1 ∧
      (discrepancy r (fun b => q '' A b)).toFinset.card = 1 ∧
      (discrepancy (r ∘ q) A).toFinset.card = 1 ∧
      (discrepancy (r ∘ q) A).toFinset.card <
        (discrepancy q A).toFinset.card + (discrepancy r (fun b => q '' A b)).toFinset.card := by
  have hq : (discrepancy q A).toFinset = {y1} := by
    ext y; simp only [Set.mem_toFinset, disc_q, Set.mem_singleton_iff, Finset.mem_singleton]
  have hr : (discrepancy r (fun b => q '' A b)).toFinset = {false} := by
    ext b; simp only [Set.mem_toFinset, disc_r, Set.mem_singleton_iff, Finset.mem_singleton]
  have hc : (discrepancy (r ∘ q) A).toFinset = {false} := by
    ext b; simp only [Set.mem_toFinset, disc_comp, Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hq, hr, hc]
  decide
end Card

end CountermodelAbsorptionAndCreation

/- Countermodel against monotonicity or antitonicity of `Δ(q, ·)` in the subset family:
    `C_b ⊆ B_b ⊆ A_b` for all `b`, yet `Δ(q, A) = ∅`, `Δ(q, B) = {false}`, `Δ(q, C) = ∅`. -/
namespace CountermodelFamilyNonMonotone

def e0 : Fin 3 := ⟨0, by decide⟩
def e1 : Fin 3 := ⟨1, by decide⟩
def e2 : Fin 3 := ⟨2, by decide⟩

def q (x : Fin 3) : Bool :=
  match x.val with
  | 0 => true
  | _ => false

def A : Bool → Set (Fin 3)
  | true => {e1}
  | false => {e1, e2}

def B : Bool → Set (Fin 3)
  | true => {e1}
  | false => {e2}

def C : Bool → Set (Fin 3)
  | true => ∅
  | false => {e2}

theorem C_subset_B : ∀ b, C b ⊆ B b := by
  intro b x hx
  cases b with
  | true => exact False.elim hx
  | false => exact hx

theorem B_subset_A : ∀ b, B b ⊆ A b := by
  intro b x hx
  cases b with
  | true => exact hx
  | false => exact Or.inr hx

theorem disc_A_empty : discrepancy q A = ∅ := by
  apply discrepancy_eq_empty_of_preservesInter
  apply Set.Subset.antisymm (image_iInter_subset q A)
  intro y hy
  rw [Set.mem_iInter] at hy
  rcases hy true with ⟨x, hx, rfl⟩
  have hxeq : x = e1 := hx
  rw [hxeq]
  refine ⟨e1, ?_, rfl⟩
  rw [Set.mem_iInter]
  intro b
  cases b with
  | true => exact rfl
  | false => exact Or.inl rfl

theorem disc_B_nonempty : discrepancy q B = {false} :=
  CountermodelConcealedIncompatibility.discrepancy_eq

theorem disc_C_empty : discrepancy q C = ∅ := by
  rw [set_eq_empty_iff]
  rintro y ⟨hy_inter, _⟩
  rw [Set.mem_iInter] at hy_inter
  rcases hy_inter true with ⟨_, hx, _⟩
  exact hx

end CountermodelFamilyNonMonotone

end QuotientObstruction

#print axioms QuotientObstruction.image_iInter_subset
#print axioms QuotientObstruction.mem_discrepancy_iff_fiber
#print axioms QuotientObstruction.discrepancy_nonempty_iff_fiber
#print axioms QuotientObstruction.preservesInter_iff_discrepancy_eq_empty
#print axioms QuotientObstruction.preservesInter_nonempty_iff_injective
#print axioms QuotientObstruction.preservesInter_all_iff_bijective
#print axioms QuotientObstruction.injective_nonSurjective_separates_empty_index
#print axioms QuotientObstruction.preservesInter_of_saturated_nonempty
#print axioms QuotientObstruction.preservesInter_of_all_but_one_saturated
#print axioms QuotientObstruction.preservesInter_of_saturated_surjective
#print axioms QuotientObstruction.saturated_not_sufficient_empty_index_nonSurjective
#print axioms QuotientObstruction.refines_preserves_exposed_incompatibility
#print axioms QuotientObstruction.comp_preserves_exposed_incompatibility
#print axioms QuotientObstruction.exposes_incompatibility_iff_no_common_fiber
#print axioms QuotientObstruction.pair_refinement_exposes_incompatibility_iff
#print axioms QuotientObstruction.additional_discrepancy_eq
#print axioms QuotientObstruction.discrepancy_comp_eq_union
#print axioms QuotientObstruction.discrepancy_comp_disjoint
#print axioms QuotientObstruction.second_quotient_adds_discrepancy_iff_fiber
#print axioms QuotientObstruction.second_quotient_adds_discrepancy_iff_source_fibers
#print axioms QuotientObstruction.discrepancy_comp_eq_image_iff
#print axioms QuotientObstruction.discrepancy_comp_of_first_preserves
#print axioms QuotientObstruction.discrepancy_comp_of_second_injective
#print axioms QuotientObstruction.card_discrepancy_comp_le
#print axioms QuotientObstruction.card_discrepancy_comp_eq_add
#print axioms QuotientObstruction.CountermodelSaturationNotNecessary.preserves_inter
#print axioms QuotientObstruction.CountermodelConcealedIncompatibility.conceals
#print axioms QuotientObstruction.CountermodelRefinementRestores.q₁_restores
#print axioms QuotientObstruction.CountermodelAbsorption.card_strictly_decreases
#print axioms QuotientObstruction.CountermodelMerging.card_strictly_subadditive
#print axioms QuotientObstruction.CountermodelAbsorptionAndCreation.card_strictly_subadditive_both_nonempty
#print axioms QuotientObstruction.CountermodelFamilyNonMonotone.disc_B_nonempty