/-!
`Aleph.«0.3.0.0.0.SeparatingLessons»` defines `Terms`, `Terms.byNeed`, `Terms.byIdentity`,
and `Terms.ofPool`, with the first pool separator and the lesson read off it.

AuthorityEffect: None.
Results hold on `Terms.separates`: when `need` differs on a witnessed pair,
the lesson on that pair differs at the two occasions.
`cover` supplies_terms for `Terms.ofPool`.
DAG section: aleph:sec_5.
Restates aleph_001.lean lines 8589-9033.
-/

namespace Aleph.SeparatingLessons

/-- A need and a lesson former. `separates` is the term that lesson holds on. -/
structure Terms (H A : Type) where
  need : H → A
  lesson : H → H → H → Bool
  separates : ∀ a b, need a ≠ need b → lesson a b a ≠ lesson a b b

/-- Upper reference. The bit asks whether the occasion carries the left end's need. -/
def Terms.byNeed {H A : Type} [DecidableEq A] (need : H → A) : Terms H A where
  need := need
  lesson := fun a _ h => decide (need h = need a)
  separates := fun _ _ hne h =>
    hne (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

/-- Memorizing lesson. The bit asks whether the occasion is the left end. -/
def Terms.byIdentity {H A : Type} [DecidableEq H] (need : H → A) : Terms H A where
  need := need
  lesson := fun a _ h => decide (h = a)
  separates := fun _ _ hne h =>
    hne (congrArg need (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm)

/-- The first feature in a supplied pool that separates `a` from `b`. -/
def firstSeparator {H : Type} (pool : List (H → Bool)) (a b : H) : Option (H → Bool) :=
  pool.find? (fun f => f a != f b)

theorem firstSeparator_ne {H : Type} {pool : List (H → Bool)} {a b : H} {f : H → Bool}
    (h : firstSeparator pool a b = some f) : f a ≠ f b := by
  unfold firstSeparator at h
  have hb : (f a != f b) = true :=
    List.find?_some (p := fun g : H → Bool => g a != g b) h
  intro he
  rw [he] at hb
  rw [bne_self_eq_false] at hb
  exact Bool.noConfusion hb

theorem firstSeparator_exists {H : Type} {pool : List (H → Bool)} {a b : H}
    (h : ∃ f ∈ pool, f a ≠ f b) : ∃ f, firstSeparator pool a b = some f := by
  cases hf : firstSeparator pool a b with
  | none =>
    obtain ⟨f, hm, hne⟩ := h
    unfold firstSeparator at hf
    rw [List.find?_eq_none] at hf
    exact absurd (bne_iff_ne.mpr hne) (hf f hm)
  | some g => exact ⟨g, rfl⟩

/-- The lesson read off a pool: the first separating feature, else the false bit. -/
def poolLesson {H : Type} (pool : List (H → Bool)) (a b : H) : H → Bool :=
  match firstSeparator pool a b with
  | some f => f
  | none => fun _ => false

theorem poolLesson_sep {H : Type} {pool : List (H → Bool)} {a b : H}
    (h : ∃ f ∈ pool, f a ≠ f b) :
    poolLesson pool a b ∈ pool ∧ poolLesson pool a b a ≠ poolLesson pool a b b := by
  obtain ⟨f, hf⟩ := firstSeparator_exists h
  unfold poolLesson
  rw [hf]
  exact ⟨List.mem_of_find?_eq_some hf, firstSeparator_ne hf⟩

/-- Need-free lesson former. `cover` is a term: each need-distinct pair meets a pool feature. -/
def Terms.ofPool {H A : Type} (need : H → A) (pool : List (H → Bool))
    (cover : ∀ a b, need a ≠ need b → ∃ f ∈ pool, f a ≠ f b) : Terms H A where
  need := need
  lesson := poolLesson pool
  separates := fun a b hne => (poolLesson_sep (cover a b hne)).2

/-- Two needs on one pool supply the same lesson former. -/
theorem ofPool_lesson_reads_no_need {H A B : Type} (pool : List (H → Bool))
    (need₁ : H → A) (need₂ : H → B)
    (c₁ : ∀ a b, need₁ a ≠ need₁ b → ∃ f ∈ pool, f a ≠ f b)
    (c₂ : ∀ a b, need₂ a ≠ need₂ b → ∃ f ∈ pool, f a ≠ f b) :
    (Terms.ofPool need₁ pool c₁).lesson = (Terms.ofPool need₂ pool c₂).lesson :=
  rfl

end Aleph.SeparatingLessons
