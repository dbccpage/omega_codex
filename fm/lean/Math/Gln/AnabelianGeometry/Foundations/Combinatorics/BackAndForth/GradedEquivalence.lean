import Mathlib

namespace PadicSections
namespace G
namespace GradedDefinability

variable {O : Type}

def FinClOn (P : O → Prop) (E : O → O → Prop) : Prop :=
  ∃ (T : Type) (_ : Finite T) (f : O → T), ∀ o o', P o → P o' → (E o o' ↔ f o = f o')

def DefinableOnSize (U : Ultrafilter ℕ) (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (n : ℕ)
    (A : Set O) : Prop :=
  ∀ s t : ℕ → O, (∀ i, sz (s i) = n) → (∀ i, sz (t i) = n) → Iso s t →
    ((∀ᶠ i in (U : Filter ℕ), s i ∈ A) ↔ (∀ᶠ i in (U : Filter ℕ), t i ∈ A))

def Step (Ext E0 E : O → O → Prop) (o o' : O) : Prop :=
  E0 o o' ∧ (∀ x, Ext o x → ∃ x', Ext o' x' ∧ E x x') ∧ (∀ x', Ext o' x' → ∃ x, Ext o x ∧ E x x')

def Lev (Ext E0 : O → O → Prop) : ℕ → O → O → Prop
  | 0 => E0
  | r + 1 => Step Ext E0 (Lev Ext E0 r)

theorem lev_equiv (Ext E0 : O → O → Prop) (h0 : Equivalence E0) :
    ∀ r, Equivalence (Lev Ext E0 r)
  | 0 => h0
  | r + 1 => by
    have ih := lev_equiv Ext E0 h0 r
    refine ⟨fun o => ⟨h0.refl o, fun x hx => ⟨x, hx, ih.refl x⟩, fun x hx => ⟨x, hx, ih.refl x⟩⟩,
      fun {o o'} h => ⟨h0.symm h.1, fun x hx => ?_, fun x hx => ?_⟩,
      fun {o o' o''} h h' => ⟨h0.trans h.1 h'.1, fun x hx => ?_, fun x hx => ?_⟩⟩
    · obtain ⟨y, hy, hE⟩ := h.2.2 x hx
      exact ⟨y, hy, ih.symm hE⟩
    · obtain ⟨y, hy, hE⟩ := h.2.1 x hx
      exact ⟨y, hy, ih.symm hE⟩
    · obtain ⟨y, hy, hE⟩ := h.2.1 x hx
      obtain ⟨z, hz, hE'⟩ := h'.2.1 y hy
      exact ⟨z, hz, ih.trans hE hE'⟩
    · obtain ⟨y, hy, hE⟩ := h'.2.2 x hx
      obtain ⟨z, hz, hE'⟩ := h.2.2 y hy
      exact ⟨z, hz, ih.trans hE' hE⟩

theorem finClOn_lev (sz : O → ℕ) (Ext E0 : O → O → Prop)
    (hExt : ∀ o x, Ext o x → sz x = sz o + 1) (h0 : ∀ s, FinClOn (fun o => sz o = s) E0) :
    ∀ r s, FinClOn (fun o => sz o = s) (Lev Ext E0 r) := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ih =>
    intro s
    obtain ⟨T, hT, f, hf⟩ := ih (s + 1)
    obtain ⟨T0, hT0, f0, hf0⟩ := h0 s
    refine ⟨T0 × Set T, inferInstance, fun o => (f0 o, {t | ∃ x, Ext o x ∧ f x = t}),
      fun o o' ho ho' => ?_⟩
    have hx : ∀ y x, sz y = s → Ext y x → sz x = s + 1 := fun y x hy he => by
      rw [hExt y x he, hy]
    constructor
    · rintro ⟨h0', h1, h2⟩
      refine Prod.ext ((hf0 o o' ho ho').1 h0') ?_
      ext t
      constructor
      · rintro ⟨x, hxe, rfl⟩
        obtain ⟨x', hx', hE⟩ := h1 x hxe
        exact ⟨x', hx', ((hf x x' (hx o x ho hxe) (hx o' x' ho' hx')).1 hE).symm⟩
      · rintro ⟨x', hx', rfl⟩
        obtain ⟨x, hxe, hE⟩ := h2 x' hx'
        exact ⟨x, hxe, (hf x x' (hx o x ho hxe) (hx o' x' ho' hx')).1 hE⟩
    · intro heq0
      have hA : f0 o = f0 o' := congrArg Prod.fst heq0
      have heq : {t | ∃ y, Ext o y ∧ f y = t} = {t | ∃ y, Ext o' y ∧ f y = t} :=
        congrArg Prod.snd heq0
      refine ⟨(hf0 o o' ho ho').2 hA, fun x hxe => ?_, fun x' hx' => ?_⟩
      · have : f x ∈ {t | ∃ y, Ext o' y ∧ f y = t} := by
          rw [← heq]; exact ⟨x, hxe, rfl⟩
        obtain ⟨x', hx', he⟩ := this
        exact ⟨x', hx', (hf x x' (hx o x ho hxe) (hx o' x' ho' hx')).2 he.symm⟩
      · have : f x' ∈ {t | ∃ y, Ext o y ∧ f y = t} := by
          rw [heq]; exact ⟨x', hx', rfl⟩
        obtain ⟨x, hxe, he⟩ := this
        exact ⟨x, hxe, (hf x x' (hx o x ho hxe) (hx o' x' ho' hx')).2 he⟩

theorem definableOnSize_class (U : Ultrafilter ℕ) (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (n : ℕ)
    (E : O → O → Prop) (hE : Equivalence E)
    (h : ∀ s t : ℕ → O, (∀ i, sz (s i) = n) → (∀ i, sz (t i) = n) → Iso s t →
      ∀ᶠ i in (U : Filter ℕ), E (s i) (t i)) (c : O) :
    DefinableOnSize U Iso sz n {o | E c o} := by
  intro s t hs ht hst
  have hh := h s t hs ht hst
  constructor
  · intro hc
    exact (hc.and hh).mono fun i hi => hE.trans hi.1 hi.2
  · intro hc
    exact (hc.and hh).mono fun i hi => hE.trans hi.1 (hE.symm hi.2)

theorem exists_level_mem_iff_of_definableOnSize (U : Ultrafilter ℕ) (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (n : ℕ)
    (E : ℕ → O → O → Prop) (A : Set O)
    (hbf : ∀ s t : ℕ → O, (∀ i, sz (s i) = n) → (∀ i, sz (t i) = n) →
      (∀ i, E i (s i) (t i)) → Iso s t)
    (hA : DefinableOnSize U Iso sz n A) :
    ∃ r, ∀ o o', sz o = n → sz o' = n → E r o o' → (o ∈ A ↔ o' ∈ A) := by
  by_contra hc
  push Not at hc
  choose s t hs ht hst hne using hc
  have hI := hA s t hs ht (hbf s t hs ht hst)
  rcases U.em (fun i => s i ∈ A) with h | h
  · have h2 : ∀ᶠ i in (U : Filter ℕ), t i ∉ A :=
      h.mono fun i hi => (hne i).elim (fun h => h.2) (fun h => absurd hi h.1)
    obtain ⟨i, hi1, hi2⟩ := ((hI.1 h).and h2).exists
    exact hi2 hi1
  · have h2 : ∀ᶠ i in (U : Filter ℕ), t i ∈ A :=
      h.mono fun i hi => (hne i).elim (fun h => absurd h.1 hi) (fun h => h.2)
    obtain ⟨i, hi1, hi2⟩ := ((hI.2 h2).and h).exists
    exact hi2 hi1

def BigOn (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ) (Ext : O → O → Prop) (n : ℕ) : Prop :=
  ∀ (o : ℕ → O), (∀ i, sz (o i) = n) → ∀ (X Y : ℕ → Set O),
    (∀ i, X i ⊆ {x | Ext (o i) x} ∧ Y i ⊆ {x | Ext (o i) x} ∧
      (i : ℕ∞) ≤ (X i).encard ∧ (i : ℕ∞) ≤ (Y i).encard) →
    ∃ x y : ℕ → O, (∀ i, x i ∈ X i ∧ y i ∈ Y i) ∧ Iso x y

theorem bound_of_big (U : Ultrafilter ℕ) (Iso : (ℕ → O) → (ℕ → O) → Prop) (sz : O → ℕ)
    (Ext : O → O → Prop) (n : ℕ) (hExt : ∀ o x, Ext o x → sz x = sz o + 1) (C : Set O)
    (hC : DefinableOnSize U Iso sz (n + 1) C) (norms_le_uniformBound : BigOn Iso sz Ext n) :
    ∃ B : ℕ, ∀ o, sz o = n →
      {x | Ext o x ∧ x ∈ C}.encard ≤ B ∨ {x | Ext o x ∧ x ∉ C}.encard ≤ B := by
  by_contra hc
  push Not at hc
  choose o hon ho using hc
  obtain ⟨x, y, hxy, hiso⟩ := norms_le_uniformBound o hon (fun i => {x | Ext (o i) x ∧ x ∈ C})
    (fun i => {x | Ext (o i) x ∧ x ∉ C})
    (fun i => ⟨fun _ h => h.1, fun _ h => h.1, (ho i).1.le, (ho i).2.le⟩)
  have hxs : ∀ i, sz (x i) = n + 1 := fun i => by rw [hExt _ _ (hxy i).1.1, hon i]
  have hys : ∀ i, sz (y i) = n + 1 := fun i => by rw [hExt _ _ (hxy i).2.1, hon i]
  have hx : ∀ᶠ i in (U : Filter ℕ), x i ∈ C := Filter.Eventually.of_forall fun i => (hxy i).1.2
  obtain ⟨i, hi⟩ := ((hC x y hxs hys hiso).1 hx).exists
  exact (hxy i).2.2 hi

end GradedDefinability
end G
end PadicSections
