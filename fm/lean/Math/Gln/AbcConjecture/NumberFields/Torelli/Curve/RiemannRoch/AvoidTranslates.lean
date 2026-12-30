import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

namespace AvoidCountableTranslates

private theorem mem_sums_iff_exists_fin {X A : Type} [AddCommGroup A] (φ : X → A) (m : ℕ)
    (a : A) : a ∈ sums φ m ↔ ∃ P : Fin m → X, ∑ j, φ (P j) = a := by
  induction m generalizing a with
  | zero =>
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [Multiset.card_eq_zero.mp hT]
      exact ⟨Fin.elim0, by simp⟩
    · rintro ⟨P, rfl⟩
      exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    constructor
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨x, T', rfl, hT'⟩ := Multiset.card_eq_succ_iff.mp hT
      obtain ⟨P, hP⟩ := (ih _).mp ⟨T', hT', rfl⟩
      refine ⟨Fin.cons x P, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero, Multiset.map_cons, Multiset.sum_cons, ← hP]
      simp only [Fin.cons_succ]
    · rintro ⟨P, rfl⟩
      obtain ⟨T, hT, hs⟩ := (ih _).mpr ⟨Fin.tail P, rfl⟩
      refine ⟨P 0 ::ₘ T, by simp [hT], ?_⟩
      rw [Multiset.map_cons, Multiset.sum_cons, hs, Fin.sum_univ_succ]
      rfl

private theorem mem_sums_add_iff {X A : Type} [AddCommGroup A] (φ : X → A) (m n : ℕ) (a : A) :
    a ∈ sums φ (m + n) ↔ ∃ b ∈ sums φ m, ∃ c ∈ sums φ n, b + c = a := by
  simp only [mem_sums_iff_exists_fin]
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨_, ⟨fun j => P (Fin.castAdd n j), rfl⟩, _, ⟨fun j => P (Fin.natAdd m j), rfl⟩,
      (Fin.sum_univ_add (fun j => φ (P j))).symm⟩
  · rintro ⟨_, ⟨P, rfl⟩, _, ⟨Q, rfl⟩, rfl⟩
    exact ⟨Fin.append P Q, by simp [Fin.sum_univ_add]⟩

private theorem exists_injective_sum_notMem {X A ι : Type} [AddCommGroup A] [Countable ι]
    (φ : X → A) (Θ : Set A) (h : ∀ a, {P | a + φ P ∈ Θ}.Finite ∨ ∀ P, a + φ P ∈ Θ) (m : ℕ)
    (O : Fin m → Set X) (hO : ∀ j, ¬(O j).Countable) (a : ι → A)
    (ha : ∀ i, ∃ y ∈ sums φ m, a i + y ∉ Θ) :
    ∃ P : Fin m → X, Function.Injective P ∧ (∀ j, P j ∈ O j) ∧ ∀ i, a i + ∑ j, φ (P j) ∉ Θ := by
  induction m generalizing a with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun i => ?_⟩
    obtain ⟨y, hy, hi⟩ := ha i
    obtain ⟨P, rfl⟩ := (mem_sums_iff_exists_fin φ 0 y).mp hy
    simpa using hi
  | succ m ih =>
    have hbad : ∀ i, ∃ y ∈ sums φ m, {P | a i + y + φ P ∈ Θ}.Finite := by
      intro i
      obtain ⟨y, hy, hi⟩ := ha i
      obtain ⟨b, hb, c, hc, rfl⟩ := (mem_sums_add_iff φ m 1 y).mp hy
      obtain ⟨Q, rfl⟩ := (mem_sums_iff_exists_fin φ 1 c).mp hc
      refine ⟨b, hb, (h _).resolve_right fun hall => hi ?_⟩
      simpa [Fin.sum_univ_one, add_assoc] using hall (Q 0)
    choose y hy hfin using hbad
    have hcount : (⋃ i, {P | a i + y i + φ P ∈ Θ}).Countable :=
      Set.countable_iUnion fun i => (hfin i).countable
    obtain ⟨x, hxO, hx⟩ : ∃ x ∈ O 0, x ∉ ⋃ i, {P | a i + y i + φ P ∈ Θ} := by
      by_contra hne
      push Not at hne
      exact hO 0 (hcount.mono hne)
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hx
    obtain ⟨P, hPi, hPO, hPa⟩ := ih (fun j => O j.succ \ {x})
      (fun j hc => hO j.succ ((hc.union (Set.countable_singleton x)).mono
        (Set.subset_sdiff_union _ _)))
      (fun i => a i + φ x) (fun i => ⟨y i, hy i, by rw [add_right_comm]; exact hx i⟩)
    refine ⟨Fin.cons x P, Fin.cons_injective_iff.mpr ⟨?_, hPi⟩, fun j => ?_, fun i => ?_⟩
    · rintro ⟨j, hj⟩
      exact (hPO j).2 hj
    · cases j using Fin.cases with
      | zero => simpa using hxO
      | succ j => simpa using (hPO j).1
    · rw [Fin.sum_univ_succ, Fin.cons_zero, ← add_assoc]
      simpa using hPa i

end AvoidCountableTranslates

open AvoidCountableTranslates in
theorem avoidanceLemmas_holds : AvoidanceLemmasOf := by
  intro _
  exact ⟨exists_injective_sum_notMem, mem_sums_iff_exists_fin, mem_sums_add_iff⟩

end AbcNumberFields.Torelli
