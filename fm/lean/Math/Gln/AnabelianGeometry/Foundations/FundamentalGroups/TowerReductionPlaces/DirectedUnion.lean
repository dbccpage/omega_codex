import Mathlib

noncomputable section
namespace PadicSections
namespace G

section
variable {ι X T : Type} [CommRing X] [Field T] (rr : X →+* T) (mem : ι → Subring X)
  (RA : ι → ValuationSubring T → Prop) (Good : ValuationSubring T → Prop)

theorem exists_valuationSubring_of_directed_layers [Nonempty ι]
    (hdir : ∀ i j, ∃ k, mem i ≤ mem k ∧ mem j ≤ mem k ∧ (∀ V, RA k V → RA i V) ∧
      (∀ V, RA k V → RA j V))
    (hcov : ∀ t : T, ∃ i, ∃ x ∈ mem i, rr x = t)
    (hex : ∀ i, ∃ V, Good V ∧ RA i V)
    (hun : ∀ i V₁ V₂, Good V₁ → Good V₂ → RA i V₁ → RA i V₂ → ∀ x ∈ mem i,
      (rr x ∈ V₁ ↔ rr x ∈ V₂)) :
    ∃ V : ValuationSubring T, ∀ i, ∃ Vi, Good Vi ∧ RA i Vi ∧ ∀ x ∈ mem i,
      (rr x ∈ V ↔ rr x ∈ Vi) := by
  choose Vf hVf using hex
  have key : ∀ i j x, x ∈ mem i → x ∈ mem j → (rr x ∈ Vf i ↔ rr x ∈ Vf j) := by
    intro i j x hi hj
    obtain ⟨k, hik, hjk, hki, hkj⟩ := hdir i j
    have a := hun i (Vf i) (Vf k) (hVf i).1 (hVf k).1 (hVf i).2 (hki _ (hVf k).2) x hi
    have b := hun j (Vf j) (Vf k) (hVf j).1 (hVf k).1 (hVf j).2 (hkj _ (hVf k).2) x hj
    exact a.trans b.symm
  let C : Set T := {t | ∃ i, ∃ x ∈ mem i, rr x = t ∧ rr x ∈ Vf i}
  have keyC : ∀ i x, x ∈ mem i → (rr x ∈ C ↔ rr x ∈ Vf i) := by
    intro i x hx
    constructor
    · rintro ⟨j, y, hy, hyx, hyV⟩
      obtain ⟨k, hik, hjk, -, -⟩ := hdir i j
      have h1 : rr y ∈ Vf k := (key j k y hy (hjk hy)).1 hyV
      rw [hyx] at h1
      exact (key i k x hx (hik hx)).2 h1
    · intro h
      exact ⟨i, x, hx, rfl, h⟩
  have hpair : ∀ t₁ t₂ : T, ∃ i, ∃ x₁ ∈ mem i, ∃ x₂ ∈ mem i, rr x₁ = t₁ ∧ rr x₂ = t₂ := by
    intro t₁ t₂
    obtain ⟨i, x₁, h₁, e₁⟩ := hcov t₁
    obtain ⟨j, x₂, h₂, e₂⟩ := hcov t₂
    obtain ⟨k, hik, hjk, -, -⟩ := hdir i j
    exact ⟨k, x₁, hik h₁, x₂, hjk h₂, e₁, e₂⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let V : ValuationSubring T :=
    { carrier := C
      mul_mem' := by
        intro a b ha hb
        obtain ⟨i, x₁, h₁, x₂, h₂, rfl, rfl⟩ := hpair a b
        have := (keyC i _ (Subring.mul_mem _ h₁ h₂)).2
        rw [map_mul] at this
        exact this (Subring.mul_mem _ ((keyC i x₁ h₁).1 ha) ((keyC i x₂ h₂).1 hb))
      one_mem' := by
        have := (keyC i₀ 1 (Subring.one_mem _)).2
        rw [map_one] at this
        exact this (ValuationSubring.one_mem _)
      add_mem' := by
        intro a b ha hb
        obtain ⟨i, x₁, h₁, x₂, h₂, rfl, rfl⟩ := hpair a b
        have := (keyC i _ (Subring.add_mem _ h₁ h₂)).2
        rw [map_add] at this
        exact this (ValuationSubring.add_mem _ _ _ ((keyC i x₁ h₁).1 ha) ((keyC i x₂ h₂).1 hb))
      zero_mem' := by
        have := (keyC i₀ 0 (Subring.zero_mem _)).2
        rw [map_zero] at this
        exact this (ValuationSubring.zero_mem _)
      neg_mem' := by
        intro a ha
        obtain ⟨i, x, hx, rfl⟩ := hcov a
        have := (keyC i _ (Subring.neg_mem _ hx)).2
        rw [map_neg] at this
        exact this (ValuationSubring.neg_mem _ _ ((keyC i x hx).1 ha))
      mem_or_inv_mem' := by
        intro a
        obtain ⟨i, x₁, h₁, x₂, h₂, rfl, e₂⟩ := hpair a a⁻¹
        rcases (Vf i).mem_or_inv_mem (rr x₁) with h | h
        · exact Or.inl ((keyC i x₁ h₁).2 h)
        · right
          rw [← e₂] at h ⊢
          exact (keyC i x₂ h₂).2 h }
  exact ⟨V, fun i => ⟨Vf i, (hVf i).1, (hVf i).2, fun x hx => keyC i x hx⟩⟩

end

end G
end PadicSections
