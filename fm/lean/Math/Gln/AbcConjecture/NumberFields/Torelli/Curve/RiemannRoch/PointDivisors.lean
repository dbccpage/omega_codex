import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace MultisetDivisors

private lemma multisetDivisor_zero {X : Type} : divisorOfMultiset (0 : Multiset X) = 0 := by
  simp [divisorOfMultiset]

private lemma multisetDivisor_cons {X : Type} (P : X) (T : Multiset X) :
    divisorOfMultiset (P ::ₘ T) = Finsupp.single P 1 + divisorOfMultiset T := by
  simp [divisorOfMultiset]

private lemma multisetDivisor_add' {X : Type} (T T' : Multiset X) : divisorOfMultiset (T + T') = divisorOfMultiset T + divisorOfMultiset T' := by
  simp [divisorOfMultiset, Multiset.map_add, Multiset.sum_add]

private lemma multisetDivisor_apply' {X : Type} (T : Multiset X) (P : X) :
    divisorOfMultiset T P = (open Classical in T.count P : ℕ) := by
  classical
  induction T using Multiset.induction_on with
  | empty => simp [multisetDivisor_zero]
  | cons Q T ih =>
    rw [multisetDivisor_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : Q = P
    · subst h; simp; ring
    · simp [h, Ne.symm h]

private lemma multisetDivisor_degree' {X : Type} (T : Multiset X) : (divisorOfMultiset T).degree = T.card := by
  induction T using Multiset.induction_on with
  | empty => simp [multisetDivisor_zero]
  | cons Q T ih =>
    rw [multisetDivisor_cons, map_add, ih, Multiset.card_cons, Finsupp.degree_apply]
    simp
    ring

private lemma multisetDivisor_injective' {X : Type} : Function.Injective (divisorOfMultiset (X := X)) := by
  classical
  intro T T' h
  ext P
  have := congrArg (fun D => D P) h
  simp only [multisetDivisor_apply'] at this
  exact_mod_cast this

private lemma exists_multisetDivisor' {X : Type} {D : X →₀ ℤ} : (∃ T, divisorOfMultiset T = D) ↔ 0 ≤ D := by
  classical
  constructor
  · rintro ⟨T, rfl⟩
    rw [Finsupp.le_def]
    intro P
    rw [multisetDivisor_apply']
    simp
  · intro hD
    rw [Finsupp.le_def] at hD
    refine ⟨Finsupp.toMultiset (D.mapRange Int.toNat (by simp)), ?_⟩
    ext P
    rw [multisetDivisor_apply']
    convert (show ((D P).toNat : ℤ) = D P from Int.toNat_of_nonneg (hD P)) using 2
    rw [Finsupp.count_toMultiset]
    simp

end MultisetDivisors

open MultisetDivisors in
theorem multisetDivisorLemmas_holds : MultisetDivisorLemmasOfDiscSum := fun {_} =>
  ⟨multisetDivisor_apply', multisetDivisor_add', multisetDivisor_degree', @multisetDivisor_injective', exists_multisetDivisor'⟩

end AbcNumberFields.Torelli
