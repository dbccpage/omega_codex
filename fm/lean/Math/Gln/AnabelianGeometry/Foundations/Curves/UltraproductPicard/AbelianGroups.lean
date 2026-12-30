import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AbelianGroupUltraproduct

variable (U : Ultrafilter ℕ) (G : ℕ → Type) [∀ i, AddCommGroup (G i)]

def eventuallyZeroAddSubgroup : AddSubgroup (∀ i, G i) where
  carrier := {f | ∀ᶠ i in (U : Filter ℕ), f i = 0}
  zero_mem' := Filter.Eventually.of_forall fun _ => rfl
  add_mem' := fun {a b} ha hb => by
    filter_upwards [ha, hb] with i h1 h2
    simp [h1, h2]
  neg_mem' := fun {a} ha => by
    filter_upwards [ha] with i h1
    simp [h1]

abbrev AddGroupUltraproduct : Type := (∀ i, G i) ⧸ eventuallyZeroAddSubgroup U G

variable {U G}

theorem mk_eq_iff (f g : ∀ i, G i) :
    (QuotientAddGroup.mk f : AddGroupUltraproduct U G) = QuotientAddGroup.mk g ↔ ∀ᶠ i in (U : Filter ℕ), f i = g i := by
  rw [QuotientAddGroup.eq]
  show (∀ᶠ i in (U : Filter ℕ), (-f + g) i = 0) ↔ _
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
  simp [neg_add_eq_zero]

theorem div_iff (N : ℕ) :
    (∀ x : AddGroupUltraproduct U G, ∃ y, N • y = x) ↔ ∀ᶠ i in (U : Filter ℕ), ∀ x : G i, ∃ y, N • y = x := by
  classical
  constructor
  · intro h
    by_contra hc
    have hc' : ∀ᶠ i in (U : Filter ℕ), ¬ ∀ x : G i, ∃ y, N • y = x := Ultrafilter.eventually_not.2 hc
    let f : ∀ i, G i := fun i =>
      if hi : ∀ x : G i, ∃ y, N • y = x then 0 else Classical.choose (not_forall.1 hi)
    obtain ⟨y, hy⟩ := h (QuotientAddGroup.mk f)
    obtain ⟨y', rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [← QuotientAddGroup.mk_nsmul, mk_eq_iff] at hy
    obtain ⟨i, hi1, hi2⟩ := (hy.and hc').exists
    have hb := Classical.choose_spec (not_forall.1 hi2)
    apply hb
    refine ⟨y' i, ?_⟩
    have hfi : f i = Classical.choose (not_forall.1 hi2) := dif_neg hi2
    rw [← hfi, ← hi1]
    rfl
  · intro h x
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
    let y : ∀ i, G i := fun i =>
      if hi : ∀ x : G i, ∃ y, N • y = x then Classical.choose (hi (f i)) else 0
    refine ⟨QuotientAddGroup.mk y, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, mk_eq_iff]
    filter_upwards [h] with i hi
    show N • y i = f i
    simp only [y, dif_pos hi]
    exact Classical.choose_spec (hi (f i))

theorem inj_iff (N m : ℕ) :
    (∃ e : Fin m → AddGroupUltraproduct U G, Function.Injective e ∧ ∀ j, N • e j = 0) ↔
      ∀ᶠ i in (U : Filter ℕ), ∃ e : Fin m → G i, Function.Injective e ∧ ∀ j, N • e j = 0 := by
  classical
  constructor
  · rintro ⟨e, he, hN⟩
    let f : Fin m → ∀ i, G i := fun j => (e j).out
    have hf : ∀ j, (QuotientAddGroup.mk (f j) : AddGroupUltraproduct U G) = e j := fun j => QuotientAddGroup.out_eq' (e j)
    have h1 : ∀ᶠ i in (U : Filter ℕ), ∀ j, N • f j i = 0 := by
      rw [Filter.eventually_all]
      intro j
      have := hN j
      rw [← hf j, ← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_zero, mk_eq_iff] at this
      exact this
    have h2 : ∀ᶠ i in (U : Filter ℕ), ∀ j j', j ≠ j' → f j i ≠ f j' i := by
      rw [Filter.eventually_all]
      intro j
      rw [Filter.eventually_all]
      intro j'
      by_cases hjj : j = j'
      · exact Filter.Eventually.of_forall fun _ h => (h hjj).elim
      · have hn : ¬ ∀ᶠ i in (U : Filter ℕ), f j i = f j' i := by
          intro h'
          apply hjj
          apply he
          rw [← hf j, ← hf j']
          exact (mk_eq_iff _ _).2 h'
        filter_upwards [Ultrafilter.eventually_not.2 hn] with i hi _ using hi
    filter_upwards [h1, h2] with i hi1 hi2
    refine ⟨fun j => f j i, fun a b hab => ?_, hi1⟩
    by_contra hne
    exact hi2 a b hne hab
  · intro h
    let e' : ∀ i, Fin m → G i := fun i =>
      if hi : ∃ e : Fin m → G i, Function.Injective e ∧ ∀ j, N • e j = 0 then Classical.choose hi
      else fun _ => 0
    have he' : ∀ᶠ i in (U : Filter ℕ), Function.Injective (e' i) ∧ ∀ j, N • e' i j = 0 := by
      filter_upwards [h] with i hi
      simp only [e', dif_pos hi]
      exact Classical.choose_spec hi
    refine ⟨fun j => QuotientAddGroup.mk (fun i => e' i j), fun a b hab => ?_, fun j => ?_⟩
    · have := (mk_eq_iff _ _).1 hab
      obtain ⟨i, hi1, hi2⟩ := (this.and he').exists
      exact hi2.1 hi1
    · show N • (QuotientAddGroup.mk (fun i => e' i j) : AddGroupUltraproduct U G) = 0
      rw [← QuotientAddGroup.mk_nsmul, ← QuotientAddGroup.mk_zero, mk_eq_iff]
      filter_upwards [he'] with i hi
      exact hi.2 j

def HasInj (X : Type) (m : ℕ) : Prop := ∃ e : Fin m → X, Function.Injective e

theorem hasInj_of_card (X : Type) [Nonempty X] (c : ℕ) (h : Nat.card X = c) (m : ℕ) :
    HasInj X m ↔ (c = 0 ∨ m ≤ c) := by
  by_cases hc : c = 0
  · subst hc
    have hi : Infinite X := by
      rcases Nat.card_eq_zero.1 h with h' | h'
      · exact (not_isEmpty_of_nonempty X h').elim
      · exact h'
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨_, (Fin.valEmbedding.trans (Infinite.natEmbedding X)).injective⟩⟩
  · have hfin : Finite X := Nat.finite_of_card_ne_zero (by omega)
    constructor
    · rintro ⟨e, he⟩
      right
      have := Nat.card_le_card_of_injective e he
      simpa [h] using this
    · rintro (h0 | hm)
      · exact (hc h0).elim
      · refine ⟨fun j => (Finite.equivFin X).symm (Fin.castLE (by omega) j), ?_⟩
        intro a b hab
        have := (Finite.equivFin X).symm.injective hab
        exact Fin.castLE_injective _ this

theorem card_of_hasInj (X : Type) (c : ℕ) (h : ∀ m, HasInj X m ↔ (c = 0 ∨ m ≤ c)) :
    Nat.card X = c := by
  by_cases hc : c = 0
  · subst hc
    have hi : Infinite X := by
      by_contra hn
      have hfin : Finite X := not_infinite_iff_finite.1 hn
      obtain ⟨e, he⟩ := (h (Nat.card X + 1)).2 (Or.inl rfl)
      have := Nat.card_le_card_of_injective e he
      simp at this
    exact Nat.card_eq_zero_of_infinite
  · have hfin : Finite X := by
      by_contra hn
      have hi : Infinite X := not_finite_iff_infinite.1 hn
      have := (h (c + 1)).1 ⟨_, (Fin.valEmbedding.trans (Infinite.natEmbedding X)).injective⟩
      omega
    apply le_antisymm
    · have := (h (Nat.card X)).1 ⟨_, (Finite.equivFin X).symm.injective⟩
      omega
    · obtain ⟨e, he⟩ := (h c).2 (Or.inr le_rfl)
      have := Nat.card_le_card_of_injective e he
      simpa using this

theorem card_eq (N c : ℕ) (h : ∀ᶠ i in (U : Filter ℕ), Nat.card {x : G i // N • x = 0} = c) :
    Nat.card {x : AddGroupUltraproduct U G // N • x = 0} = c := by
  apply card_of_hasInj
  intro m
  have e1 : ∀ (X : Type) [AddCommGroup X], HasInj {x : X // N • x = 0} m ↔
      ∃ e : Fin m → X, Function.Injective e ∧ ∀ j, N • e j = 0 := by
    intro X _
    constructor
    · rintro ⟨e, he⟩
      exact ⟨fun j => (e j).1, fun a b hab => he (Subtype.ext hab), fun j => (e j).2⟩
    · rintro ⟨e, he, hN⟩
      exact ⟨fun j => ⟨e j, hN j⟩, fun a b hab => he (congrArg Subtype.val hab)⟩
  rw [e1, inj_iff]
  have h2 : ∀ᶠ i in (U : Filter ℕ), ((∃ e : Fin m → G i, Function.Injective e ∧ ∀ j, N • e j = 0) ↔
      (c = 0 ∨ m ≤ c)) := by
    filter_upwards [h] with i hi
    have : Nonempty {x : G i // N • x = 0} := ⟨⟨0, smul_zero _⟩⟩
    rw [← e1]
    exact hasInj_of_card _ c hi m
  rw [Filter.eventually_congr h2]
  exact Filter.eventually_const

end AbelianGroupUltraproduct
end G
end PadicSections
