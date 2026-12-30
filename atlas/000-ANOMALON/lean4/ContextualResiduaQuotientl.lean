import Mathlib

universe u v w

namespace ContextualResidual

variable {X : Type u} {A : Type v} {Y : Type w}

def run (step : X → A → X) (x : X) : List A → X
  | [] => x
  | a :: rest => run step (step x a) rest

def ContextEq (step : X → A → X) (p : X → Y) (x y : X) : Prop :=
  ∀ word : List A, p (run step x word) = p (run step y word)

theorem contextEq_equivalence (step : X → A → X) (p : X → Y) :
    Equivalence (ContextEq step p) := by
  constructor
  · intro x word
    rfl
  · intro x y hxy word
    exact (hxy word).symm
  · intro x y z hxy hyz word
    exact (hxy word).trans (hyz word)

theorem contextEq_observation (step : X → A → X) (p : X → Y)
    {x y : X} (hxy : ContextEq step p x y) : p x = p y := by
  simpa [run] using hxy []

theorem contextEq_transition (step : X → A → X) (p : X → Y)
    {x y : X} (hxy : ContextEq step p x y) (a : A) :
    ContextEq step p (step x a) (step y a) := by
  intro word
  simpa [run] using hxy (a :: word)

theorem contextEq_greatest
    (step : X → A → X) (p : X → Y)
    (R : X → X → Prop)
    (hobs : ∀ x y, R x y → p x = p y)
    (hstep : ∀ x y a, R x y → R (step x a) (step y a))
    {x y : X} (hxy : R x y) : ContextEq step p x y := by
  have aux :
      ∀ word : List A, ∀ x y, R x y →
        p (run step x word) = p (run step y word) := by
    intro word
    induction word with
    | nil =>
        intro x y hxy
        simpa [run] using hobs x y hxy
    | cons a rest ih =>
        intro x y hxy
        simpa [run] using ih (step x a) (step y a) (hstep x y a hxy)
  intro word
  exact aux word x y hxy

def contextualSetoid (step : X → A → X) (p : X → Y) : Setoid X where
  r := ContextEq step p
  iseqv := contextEq_equivalence step p

def quotientObservation (s : Setoid X) (p : X → Y)
    (hobs : ∀ x y, s.r x y → p x = p y) : Quotient s → Y :=
  Quotient.lift p (by
    intro x y hxy
    exact hobs x y hxy)

def quotientTransition (s : Setoid X) (step : X → A → X)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a))
    (a : A) : Quotient s → Quotient s :=
  Quotient.lift (fun x : X => Quotient.mk s (step x a)) (by
    intro x y hxy
    exact Quotient.sound (hstep a x y hxy))

@[simp] theorem quotientObservation_mk (s : Setoid X) (p : X → Y)
    (hobs : ∀ x y, s.r x y → p x = p y) (x : X) :
    quotientObservation s p hobs (Quotient.mk s x) = p x := by
  simp [quotientObservation]

@[simp] theorem quotientTransition_mk (s : Setoid X) (step : X → A → X)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a))
    (a : A) (x : X) :
    quotientTransition s step hstep a (Quotient.mk s x) =
      Quotient.mk s (step x a) := by
  simp [quotientTransition]

def contextualQuotientObservation (step : X → A → X) (p : X → Y) :
    Quotient (contextualSetoid step p) → Y :=
  quotientObservation (contextualSetoid step p) p (by
    intro x y hxy
    exact contextEq_observation step p hxy)

def contextualQuotientTransition (step : X → A → X) (p : X → Y) (a : A) :
    Quotient (contextualSetoid step p) →
      Quotient (contextualSetoid step p) :=
  quotientTransition (contextualSetoid step p) step
    (by
      intro a x y hxy
      exact contextEq_transition step p hxy a)
    a

@[simp] theorem contextualQuotientObservation_mk
    (step : X → A → X) (p : X → Y) (x : X) :
    contextualQuotientObservation step p
      (Quotient.mk (contextualSetoid step p) x) = p x := by
  simp [contextualQuotientObservation]

@[simp] theorem contextualQuotientTransition_mk
    (step : X → A → X) (p : X → Y) (a : A) (x : X) :
    contextualQuotientTransition step p a
      (Quotient.mk (contextualSetoid step p) x) =
        Quotient.mk (contextualSetoid step p) (step x a) := rfl

def factorToContextual
    (step : X → A → X) (p : X → Y) (s : Setoid X)
    (hobs : ∀ x y, s.r x y → p x = p y)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a)) :
    Quotient s → Quotient (contextualSetoid step p) :=
  Quotient.lift
    (fun x : X => Quotient.mk (contextualSetoid step p) x)
    (by
      intro x y hxy
      exact Quotient.sound (contextEq_greatest step p s.r hobs (fun x y a => hstep a x y) hxy))

theorem factorToContextual_surjective
    (step : X → A → X) (p : X → Y) (s : Setoid X)
    (hobs : ∀ x y, s.r x y → p x = p y)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a)) :
    Function.Surjective (factorToContextual step p s hobs hstep) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨Quotient.mk s x, by simp [factorToContextual]⟩

theorem factorToContextual_observation
    (step : X → A → X) (p : X → Y) (s : Setoid X)
    (hobs : ∀ x y, s.r x y → p x = p y)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a))
    (q : Quotient s) :
    contextualQuotientObservation step p
        (factorToContextual step p s hobs hstep q) =
      quotientObservation s p hobs q := by
  refine Quotient.inductionOn q ?_
  intro x
  simp [factorToContextual, contextualQuotientObservation, quotientObservation]

theorem factorToContextual_transition
    (step : X → A → X) (p : X → Y) (s : Setoid X)
    (hobs : ∀ x y, s.r x y → p x = p y)
    (hstep : ∀ a x y, s.r x y → s.r (step x a) (step y a))
    (a : A) (q : Quotient s) :
    factorToContextual step p s hobs hstep
        (quotientTransition s step hstep a q) =
      contextualQuotientTransition step p a
        (factorToContextual step p s hobs hstep q) := by
  refine Quotient.inductionOn q ?_
  intro x
  simp [factorToContextual, quotientTransition, contextualQuotientTransition]

def refineAt (step : X → A → X) (p : X → Y) : Nat → X → X → Prop
  | 0 => fun x y => p x = p y
  | Nat.succ n =>
      fun x y =>
        p x = p y ∧ ∀ a, refineAt step p n (step x a) (step y a)

theorem refineAt_equivalence (step : X → A → X) (p : X → Y) (n : Nat) :
    Equivalence (refineAt step p n) := by
  induction n with
  | zero =>
      constructor
      · intro x
        rfl
      · intro x y hxy
        exact hxy.symm
      · intro x y z hxy hyz
        exact hxy.trans hyz
  | succ n ih =>
      constructor
      · intro x
        exact ⟨rfl, fun a => ih.refl (step x a)⟩
      · intro x y hxy
        exact ⟨hxy.1.symm, fun a => ih.symm (hxy.2 a)⟩
      · intro x y z hxy hyz
        exact ⟨hxy.1.trans hyz.1, fun a => ih.trans (hxy.2 a) (hyz.2 a)⟩

def refinementSetoid (step : X → A → X) (p : X → Y) (n : Nat) : Setoid X where
  r := refineAt step p n
  iseqv := refineAt_equivalence step p n

theorem refineAt_iff_bounded (step : X → A → X) (p : X → Y)
    (n : Nat) (x y : X) :
    refineAt step p n x y ↔
      ∀ word : List A, word.length ≤ n →
        p (run step x word) = p (run step y word) := by
  induction n generalizing x y with
  | zero =>
      constructor
      · intro h word hw
        cases word with
        | nil =>
            exact h
        | cons a rest =>
            have hlen : rest.length + 1 ≤ 0 := by
              simpa using hw
            omega
      · intro h
        simpa [refineAt, run] using h [] (by simp)
  | succ n ih =>
      constructor
      · intro h word hw
        cases word with
        | nil =>
            simpa [run] using h.1
        | cons a rest =>
            have hlen : rest.length ≤ n := by
              have ht := hw
              simp at ht
              omega
            have htail :=
              (ih (step x a) (step y a)).1 (h.2 a) rest hlen
            simpa [run] using htail
      · intro h
        refine ⟨?_, ?_⟩
        · simpa [run] using h [] (by simp)
        · intro a
          apply (ih (step x a) (step y a)).2
          intro word hw
          have hlen : (a :: word).length ≤ Nat.succ n := by
            simp
            omega
          simpa [run] using h (a :: word) hlen

theorem refineAt_mono (step : X → A → X) (p : X → Y)
    {m n : Nat} (hmn : m ≤ n) {x y : X}
    (hxy : refineAt step p n x y) : refineAt step p m x y := by
  apply (refineAt_iff_bounded step p m x y).2
  intro word hw
  exact (refineAt_iff_bounded step p n x y).1 hxy word
    (Nat.le_trans hw hmn)

theorem contextEq_iff_all_refinements (step : X → A → X) (p : X → Y)
    (x y : X) :
    ContextEq step p x y ↔ ∀ n, refineAt step p n x y := by
  constructor
  · intro h n
    apply (refineAt_iff_bounded step p n x y).2
    intro word _
    exact h word
  · intro h word
    exact (refineAt_iff_bounded step p word.length x y).1
      (h word.length) word (Nat.le_refl _)

noncomputable def quotientFintype (s : Setoid X) [Fintype X] :
    Fintype (Quotient s) :=
  @Fintype.ofSurjective _ _ (Classical.decEq _) _ (fun x : X => Quotient.mk s x) (by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    exact ⟨x, rfl⟩)

noncomputable def partitionCount (step : X → A → X) (p : X → Y)
    [Fintype X] (n : Nat) : Nat :=
  @Fintype.card (Quotient (refinementSetoid step p n))
    (quotientFintype (refinementSetoid step p n))

def refinementMap (step : X → A → X) (p : X → Y) (n : Nat) :
    Quotient (refinementSetoid step p (Nat.succ n)) →
      Quotient (refinementSetoid step p n) :=
  Quotient.lift
    (fun x : X => Quotient.mk (refinementSetoid step p n) x)
    (by
      intro x y hxy
      exact Quotient.sound
        (refineAt_mono step p (Nat.le_succ n) hxy))

@[simp] theorem refinementMap_mk
    (step : X → A → X) (p : X → Y) (n : Nat) (x : X) :
    refinementMap step p n
        (Quotient.mk (refinementSetoid step p (Nat.succ n)) x) =
      Quotient.mk (refinementSetoid step p n) x := by
  simp [refinementMap]

theorem refinementMap_surjective
    (step : X → A → X) (p : X → Y) (n : Nat) :
    Function.Surjective (refinementMap step p n) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨Quotient.mk (refinementSetoid step p (Nat.succ n)) x, by simp⟩

theorem refinementMap_not_injective
    (step : X → A → X) (p : X → Y) (n : Nat)
    (hsplit : ∃ x y, refineAt step p n x y ∧
      ¬ refineAt step p (Nat.succ n) x y) :
    ¬ Function.Injective (refinementMap step p n) := by
  intro hinj
  rcases hsplit with ⟨x, y, hxy, hnot⟩
  have hmap :
      refinementMap step p n
          (Quotient.mk (refinementSetoid step p (Nat.succ n)) x) =
        refinementMap step p n
          (Quotient.mk (refinementSetoid step p (Nat.succ n)) y) := by
    simp only [refinementMap_mk]
    exact Quotient.sound hxy
  have hquot :
      Quotient.mk (refinementSetoid step p (Nat.succ n)) x =
        Quotient.mk (refinementSetoid step p (Nat.succ n)) y :=
    hinj hmap
  exact hnot (Quotient.exact hquot)

theorem strict_refinement_witness
    (step : X → A → X) (p : X → Y) (n : Nat) :
    (¬ ∀ x y, refineAt step p n x y ↔
      refineAt step p (Nat.succ n) x y) →
    ∃ x y, refineAt step p n x y ∧
      ¬ refineAt step p (Nat.succ n) x y := by
  classical
  intro hneq
  by_contra hnone
  apply hneq
  intro x y
  constructor
  · intro hxy
    by_contra hsucc
    exact hnone ⟨x, y, hxy, hsucc⟩
  · intro hsucc
    exact refineAt_mono step p (Nat.le_succ n) hsucc

theorem partitionCount_le_states
    (step : X → A → X) (p : X → Y) [Fintype X] (n : Nat) :
    partitionCount step p n ≤ Fintype.card X := by
  classical
  letI : Fintype (Quotient (refinementSetoid step p n)) :=
    quotientFintype (refinementSetoid step p n)
  change Fintype.card (Quotient (refinementSetoid step p n)) ≤ Fintype.card X
  exact Fintype.card_le_of_surjective
    (fun x : X => Quotient.mk (refinementSetoid step p n) x)
    (by
      intro q
      refine Quotient.inductionOn q ?_
      intro x
      exact ⟨x, rfl⟩)

theorem partitionCount_mono
    (step : X → A → X) (p : X → Y) [Fintype X] (n : Nat) :
    partitionCount step p n ≤ partitionCount step p (Nat.succ n) := by
  classical
  letI : Fintype (Quotient (refinementSetoid step p n)) :=
    quotientFintype (refinementSetoid step p n)
  letI : Fintype (Quotient (refinementSetoid step p (Nat.succ n))) :=
    quotientFintype (refinementSetoid step p (Nat.succ n))
  change Fintype.card (Quotient (refinementSetoid step p n)) ≤
    Fintype.card (Quotient (refinementSetoid step p (Nat.succ n)))
  exact Fintype.card_le_of_surjective (refinementMap step p n)
    (refinementMap_surjective step p n)

theorem partitionCount_strict
    (step : X → A → X) (p : X → Y) [Fintype X] (n : Nat)
    (hneq : ¬ ∀ x y, refineAt step p n x y ↔
      refineAt step p (Nat.succ n) x y) :
    partitionCount step p n < partitionCount step p (Nat.succ n) := by
  classical
  letI : Fintype (Quotient (refinementSetoid step p n)) :=
    quotientFintype (refinementSetoid step p n)
  letI : Fintype (Quotient (refinementSetoid step p (Nat.succ n))) :=
    quotientFintype (refinementSetoid step p (Nat.succ n))
  have hsplit := strict_refinement_witness step p n hneq
  change Fintype.card (Quotient (refinementSetoid step p n)) <
    Fintype.card (Quotient (refinementSetoid step p (Nat.succ n)))
  exact Fintype.card_lt_of_surjective_not_injective
    (refinementMap step p n)
    (refinementMap_surjective step p n)
    (refinementMap_not_injective step p n hsplit)

theorem strictSequenceBound (c : Nat → Nat) :
    ∀ k, (∀ i, i < k → c i < c (Nat.succ i)) →
      c 0 + k ≤ c k := by
  intro k
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hstrict
      have hprev : c 0 + k ≤ c k :=
        ih (by
          intro i hi
          exact hstrict i (Nat.lt_succ_of_lt hi))
      have hlast : c k < c (Nat.succ k) :=
        hstrict k (Nat.lt_succ_self k)
      change c 0 + (k + 1) ≤ c (k + 1)
      change c k < c (k + 1) at hlast
      omega

theorem exists_stable_refinement_round
    (step : X → A → X) (p : X → Y) [Fintype X] :
    ∃ n, n ≤ Fintype.card X ∧
      ∀ x y, refineAt step p n x y ↔
        refineAt step p (Nat.succ n) x y := by
  classical
  let N : Nat := Fintype.card X
  by_contra hno
  have hnonstable :
      ∀ n, n ≤ N →
        ¬ (∀ x y, refineAt step p n x y ↔
          refineAt step p (Nat.succ n) x y) := by
    intro n hn hstable
    apply hno
    exact ⟨n, by simpa [N] using hn, hstable⟩
  have hstrict :
      ∀ i, i < Nat.succ N →
        partitionCount step p i <
          partitionCount step p (Nat.succ i) := by
    intro i hi
    exact partitionCount_strict step p i (hnonstable i (by omega))
  have hlower :
      partitionCount step p 0 + Nat.succ N ≤
        partitionCount step p (Nat.succ N) :=
    strictSequenceBound (partitionCount step p) (Nat.succ N) hstrict
  have hupper : partitionCount step p (Nat.succ N) ≤ N := by
    simpa [N] using partitionCount_le_states step p (Nat.succ N)
  omega

theorem finite_refinement_computes_contextual
    (step : X → A → X) (p : X → Y) [Fintype X] :
    ∃ n, n ≤ Fintype.card X ∧
      ∀ x y, refineAt step p n x y ↔ ContextEq step p x y := by
  rcases exists_stable_refinement_round step p with ⟨n, hn, hstable⟩
  refine ⟨n, hn, ?_⟩
  intro x y
  constructor
  · intro hxy
    have hobs : ∀ u v, refineAt step p n u v → p u = p v := by
      intro u v huv
      have hs := (hstable u v).mp huv
      change p u = p v ∧
        (∀ a, refineAt step p n (step u a) (step v a)) at hs
      exact hs.1
    have hstep :
        ∀ u v a, refineAt step p n u v →
          refineAt step p n (step u a) (step v a) := by
      intro u v a huv
      have hs := (hstable u v).mp huv
      change p u = p v ∧
        (∀ a, refineAt step p n (step u a) (step v a)) at hs
      exact hs.2 a
    exact contextEq_greatest step p (refineAt step p n) hobs hstep hxy
  · intro hctx
    exact (contextEq_iff_all_refinements step p x y).mp hctx n

theorem finite_distinguishing_word_bound
    (step : X → A → X) (p : X → Y) [Fintype X]
    {x y : X} (hnot : ¬ ContextEq step p x y) :
    ∃ word : List A, word.length ≤ Fintype.card X ∧
      p (run step x word) ≠ p (run step y word) := by
  classical
  rcases finite_refinement_computes_contextual step p with
    ⟨n, hn, hcompute⟩
  have hnotref : ¬ refineAt step p n x y := by
    intro hxy
    exact hnot ((hcompute x y).mp hxy)
  have hnotall :
      ¬ ∀ word : List A, word.length ≤ n →
        p (run step x word) = p (run step y word) := by
    intro hall
    exact hnotref ((refineAt_iff_bounded step p n x y).2 hall)
  have hex :
      ∃ word : List A, word.length ≤ n ∧
        p (run step x word) ≠ p (run step y word) := by
    push_neg at hnotall
    exact hnotall
  rcases hex with ⟨word, hlen, hneq⟩
  exact ⟨word, Nat.le_trans hlen hn, hneq⟩

/-- Sharper count: the rounds needed and the classes of the first observation together never
exceed the number of states. -/
theorem refinement_rounds_add_classes_le
    (step : X → A → X) (p : X → Y) [Fintype X] :
    ∃ n, n + partitionCount step p 0 ≤ Fintype.card X ∧
      ∀ x y, refineAt step p n x y ↔ ContextEq step p x y := by
  classical
  have hstable : ∃ n, n + partitionCount step p 0 ≤ Fintype.card X ∧
      ∀ x y, refineAt step p n x y ↔ refineAt step p (Nat.succ n) x y := by
    by_contra hno
    have h0 := partitionCount_le_states step p 0
    let k := Fintype.card X - partitionCount step p 0 + 1
    have hstrict : ∀ i, i < k → partitionCount step p i < partitionCount step p (Nat.succ i) :=
      fun i hi => partitionCount_strict step p i fun hst => hno ⟨i, by omega, hst⟩
    have hlow := strictSequenceBound (partitionCount step p) k hstrict
    have hup := partitionCount_le_states step p k
    omega
  rcases hstable with ⟨n, hn, hst⟩
  refine ⟨n, hn, fun x y => ⟨fun hxy => ?_, fun h => (contextEq_iff_all_refinements step p x y).mp h n⟩⟩
  exact contextEq_greatest step p (refineAt step p n)
    (fun u v huv => ((hst u v).mp huv).1) (fun u v a huv => ((hst u v).mp huv).2 a) hxy

/-- Fewer rounds than states, and a separating word shorter than the number of states. -/
theorem refinement_rounds_lt_states
    (step : X → A → X) (p : X → Y) [Fintype X] [Nonempty X] :
    ∃ n, n < Fintype.card X ∧
      (∀ x y, refineAt step p n x y ↔ ContextEq step p x y) ∧
      ∀ x y, ¬ ContextEq step p x y →
        ∃ word : List A, word.length ≤ n ∧ p (run step x word) ≠ p (run step y word) := by
  classical
  obtain ⟨n, hn, h⟩ := refinement_rounds_add_classes_le step p
  have hpos : 0 < partitionCount step p 0 := by
    letI : Fintype (Quotient (refinementSetoid step p 0)) := quotientFintype (refinementSetoid step p 0)
    exact Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary X)⟩
  refine ⟨n, by omega, h, fun x y hxy => ?_⟩
  by_contra hno
  refine hxy ((h x y).mp ((refineAt_iff_bounded step p n x y).2 fun word hw => ?_))
  by_contra hne
  exact hno ⟨word, hw, hne⟩

def runPartial (step : X → A → Option X) (x : X) : List A → Option X
  | [] => some x
  | a :: rest =>
      match step x a with
      | none => none
      | some x' => runPartial step x' rest

def PartialContextEq (step : X → A → Option X) (p : X → Y)
    (x y : X) : Prop :=
  ∀ word : List A,
    Option.map p (runPartial step x word) =
      Option.map p (runPartial step y word)

theorem partialContextEq_equivalence
    (step : X → A → Option X) (p : X → Y) :
    Equivalence (PartialContextEq step p) := by
  constructor
  · intro x word
    rfl
  · intro x y hxy word
    exact (hxy word).symm
  · intro x y z hxy hyz word
    exact (hxy word).trans (hyz word)

theorem partialContextEq_observation
    (step : X → A → Option X) (p : X → Y)
    {x y : X} (hxy : PartialContextEq step p x y) : p x = p y := by
  have h0 := hxy []
  simpa [PartialContextEq, runPartial] using h0

theorem partialContextEq_preserves_definedness
    (step : X → A → Option X) (p : X → Y)
    {x y : X} (hxy : PartialContextEq step p x y) (a : A) :
    (step x a).isSome = (step y a).isSome := by
  have h' := hxy [a]
  cases hx : step x a <;> cases hy : step y a <;>
    simp [PartialContextEq, runPartial, hx, hy] at h' ⊢

theorem partialContextEq_after_defined
    (step : X → A → Option X) (p : X → Y)
    {x y x' y' : X} (hxy : PartialContextEq step p x y) (a : A)
    (hx : step x a = some x') (hy : step y a = some y') :
    PartialContextEq step p x' y' := by
  intro word
  simpa [PartialContextEq, runPartial, hx, hy] using hxy (a :: word)

inductive CounterState
  | halted
  | continuing
  deriving DecidableEq

def counterObservation (_ : CounterState) : Unit := ()

def counterStep : CounterState → Unit → Option CounterState
  | .halted, _ => none
  | .continuing, _ => some .continuing

theorem terminal_observation_agreement_not_enough :
    counterObservation CounterState.halted =
        counterObservation CounterState.continuing ∧
      (counterStep CounterState.halted ()).isSome ≠
        (counterStep CounterState.continuing ()).isSome := by
  constructor
  · rfl
  · decide

theorem counterStates_not_partial_contextually_equivalent :
    ¬ PartialContextEq counterStep counterObservation
      CounterState.halted CounterState.continuing := by
  intro hxy
  have hdefined :=
    partialContextEq_preserves_definedness
      counterStep counterObservation hxy ()
  simp [counterStep] at hdefined

#print axioms ContextualResidual.contextEq_equivalence
#print axioms ContextualResidual.contextEq_greatest
#print axioms ContextualResidual.factorToContextual_surjective
#print axioms ContextualResidual.factorToContextual_observation
#print axioms ContextualResidual.factorToContextual_transition
#print axioms ContextualResidual.partitionCount_strict

#print axioms ContextualResidual.refinement_rounds_add_classes_le
#print axioms ContextualResidual.refinement_rounds_lt_states
