import Mathlib

noncomputable section

universe u

namespace PadicSections
namespace V

section

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem Sec4RUnifA_coset_lt (V : ValuationSubring F) {γ c a b : V.ValueGroup} (hγ0 : 0 < γ)
    (hc : c ≤ γ) (ha : a < 1) (hb : γ ≤ b) (h : c * a = b) : False := by
  have h1 : c * a ≤ γ * a := mul_le_mul_left hc a
  have h2 : γ * a < γ := mul_lt_of_lt_one_right hγ0 ha
  rw [← h] at hb
  exact lt_irrefl _ (hb.trans_lt (h1.trans_lt h2))

theorem Sec4RUnifA_coset (L : IntermediateField K F) (V : ValuationSubring F) {π : F}
    (hπ0 : π ≠ 0) (hπ : ∀ c ∈ L, V.valuation c < 1 → V.valuation c ≤ V.valuation π)
    {c a b : F} (hcL : c ∈ L) (ha1 : V.valuation π ≤ V.valuation a) (ha2 : V.valuation a < 1)
    (hb1 : V.valuation π ≤ V.valuation b) (hb2 : V.valuation b < 1)
    (h : V.valuation c * V.valuation a = V.valuation b) : V.valuation a = V.valuation b := by
  have hγ0 : 0 < V.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0)
  rcases lt_trichotomy (V.valuation c) 1 with hc | hc | hc
  · exact (Sec4RUnifA_coset_lt V hγ0 (hπ c hcL hc) ha2 hb1 h).elim
  · rw [hc, one_mul] at h; exact h
  · have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact absurd hc (not_lt.2 zero_le)
    have hci : V.valuation c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hc
    have h' : V.valuation c⁻¹ * V.valuation b = V.valuation a := by
      rw [← h, map_inv₀, ← mul_assoc, inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 hc0), one_mul]
    exact (Sec4RUnifA_coset_lt V hγ0 (hπ _ (L.inv_mem hcL) hci) hb2 ha1 h').elim

end


section

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem Sec4RUnifA_linInd (L : IntermediateField K F) (V : ValuationSubring F) {π : F}
    (hπ0 : π ≠ 0) (hπ : ∀ c ∈ L, V.valuation c < 1 → V.valuation c ≤ V.valuation π)
    {ι : Type u} (y : ι → F) (hy1 : ∀ i, V.valuation π ≤ V.valuation (y i))
    (hy2 : ∀ i, V.valuation (y i) < 1)
    (hinj : ∀ i j, V.valuation (y i) = V.valuation (y j) → i = j) : LinearIndependent L y := by
  classical
  have hγ0 : 0 < V.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ0)
  have hy0 : ∀ i, y i ≠ 0 := fun i h0 => by
    have := hy1 i; rw [h0, map_zero] at this; exact absurd hγ0 (not_lt.2 this)
  rw [linearIndependent_iff']
  intro s g hsum i0 hi0
  by_contra hg0
  let s1 := s.filter fun i => g i ≠ 0
  have hs1 : s1.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, hg0⟩⟩
  let w : ι → V.ValueGroup := fun i => V.valuation ((g i : F) * y i)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s1 w hs1
  have hgm : (g m : F) ≠ 0 := by
    intro h; exact (Finset.mem_filter.1 hm).2 (Subtype.ext h)
  have hwm : w m ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hgm (hy0 m))
  have hlt : ∀ j ∈ s1.erase m, w j < w m := by
    intro j hj
    obtain ⟨hjm, hj1⟩ := Finset.mem_erase.1 hj
    refine lt_of_le_of_ne (hmax j hj1) fun heq => hjm ?_
    have hgj : (g j : F) ≠ 0 := by
      intro h; exact (Finset.mem_filter.1 hj1).2 (Subtype.ext h)
    refine hinj j m (Sec4RUnifA_coset L V hπ0 hπ (c := (g m : F)⁻¹ * g j)
      (L.mul_mem (L.inv_mem (g m).2) (g j).2) (hy1 j) (hy2 j) (hy1 m) (hy2 m) ?_)
    have heq' : V.valuation (g j : F) * V.valuation (y j) =
        V.valuation (g m : F) * V.valuation (y m) := by
      simpa [w, map_mul] using heq
    rw [map_mul, map_inv₀, mul_assoc, heq', ← mul_assoc,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff _).2 hgm), one_mul]
  have hs : ∑ i ∈ s, g i • y i = ∑ i ∈ s1, (g i : F) * y i := by
    rw [Finset.sum_filter_of_ne]
    · rfl
    · intro i _ hne h0
      exact hne (by rw [h0]; simp)
  rw [hs, ← Finset.add_sum_erase s1 _ hm] at hsum
  have hrest : V.valuation (∑ j ∈ s1.erase m, (g j : F) * y j) < w m :=
    Valuation.map_sum_lt _ hwm hlt
  have := Valuation.map_add_eq_of_lt_left V.valuation hrest
  rw [hsum, map_zero] at this
  exact hwm this.symm

theorem Sec4RUnifA_unif (L : IntermediateField K F) [FiniteDimensional L F]
    (V : ValuationSubring F) {π : F} (hπ0 : π ≠ 0) (hπ1 : V.valuation π < 1)
    (hπ : ∀ c ∈ L, V.valuation c < 1 → V.valuation c ≤ V.valuation π) :
    ∃ t : F, V.valuation t < 1 ∧ ∀ a : F, V.valuation a < 1 → V.valuation a ≤ V.valuation t := by
  classical
  let T : Set V.ValueGroup :=
    {δ | V.valuation π ≤ δ ∧ δ < 1 ∧ ∃ a : F, V.valuation a = δ}
  have hfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, hsT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank L F + 1)
    have hex : ∀ δ : s, ∃ a : F, V.valuation a = δ := fun δ => (hsT δ.2).2.2
    choose y hy using hex
    have hli : LinearIndependent L y := by
      refine Sec4RUnifA_linInd L V hπ0 hπ y (fun δ => ?_) (fun δ => ?_) (fun i j h => ?_)
      · rw [hy]; exact (hsT δ.2).1
      · rw [hy]; exact (hsT δ.2).2.1
      · rw [hy, hy] at h; exact Subtype.ext h
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hcard] at this
    omega
  obtain ⟨δ, hδT, hδmax⟩ := Set.exists_max_image T id hfin ⟨_, le_rfl, hπ1, π, rfl⟩
  obtain ⟨hδ1, hδ2, t, ht⟩ := hδT
  refine ⟨t, ht ▸ hδ2, fun a ha => ?_⟩
  rw [ht]
  by_cases h : V.valuation π ≤ V.valuation a
  · exact hδmax _ ⟨h, ha, a, rfl⟩
  · exact (le_of_lt (not_le.1 h)).trans hδ1

end

end V
end PadicSections
