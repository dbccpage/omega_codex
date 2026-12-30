import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace LinearIndependenceDescent

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem descent {α : Type} (L : IntermediateField K Ω)
    (hfix : ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L)
    (τ : (Ω ≃ₐ[K] Ω) → α → α) (hτ : ∀ σ, Function.Surjective (τ σ)) (V : Set (α → Ω))
    (hV : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → ∃ q : α → Ω, ∀ g ∈ V, ∀ x, g (τ σ x) = q x * σ (g x))
    {ι : Type} [Fintype ι] (g : ι → α → Ω) (hg : ∀ i, g i ∈ V) (hli : LinearIndependent L g) :
    LinearIndependent Ω g := by
  rw [Fintype.linearIndependent_iff]
  by_contra hne
  push_neg at hne
  let s : (ι → Ω) → ℕ := fun c => (Finset.univ.filter fun i => c i ≠ 0).card
  have hex : ∃ m, ∃ c : ι → Ω, (∑ i, c i • g i = 0) ∧ c ≠ 0 ∧ s c = m := by
    obtain ⟨c, hc, i, hi⟩ := hne
    exact ⟨_, c, hc, fun h0 => hi (congrFun h0 i), rfl⟩
  obtain ⟨c, hcR, hc0, hcs⟩ := Nat.find_spec hex
  obtain ⟨i0, hi0⟩ : ∃ i, c i ≠ 0 := by
    by_contra hh; push_neg at hh; exact hc0 (funext hh)
  let c' : ι → Ω := fun i => (c i0)⁻¹ * c i
  have h0 : ∀ z, ∑ i, c' i * g i z = 0 := by
    intro z
    have := congrFun hcR z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [c', mul_assoc, ← Finset.mul_sum, this, mul_zero]
  have hc'0 : ∀ i, c' i = 0 ↔ c i = 0 := by
    intro i; simp [c', hi0]
  have hc'1 : c' i0 = 1 := by simp [c', hi0]
  have hfixd : ∀ σ : Ω ≃ₐ[K] Ω, (∀ x ∈ L, σ x = x) → ∀ i, σ (c' i) = c' i := by
    intro σ hσ
    obtain ⟨q, hq⟩ := hV σ hσ
    let d : ι → Ω := fun i => σ (c' i) - c' i
    by_contra hnd
    push_neg at hnd
    obtain ⟨i1, hi1⟩ := hnd
    have hdR : ∑ i, d i • g i = 0 := by
      funext y
      obtain ⟨x, rfl⟩ := hτ σ y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, d, sub_mul,
        Finset.sum_sub_distrib, h0, sub_zero]
      calc ∑ i, σ (c' i) * g i (τ σ x) = ∑ i, σ (c' i) * (q x * σ (g i x)) :=
            Finset.sum_congr rfl fun i _ => by rw [hq (g i) (hg i) x]
        _ = q x * σ (∑ i, c' i * g i x) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul σ (c' i) (g i x)]; ring
        _ = 0 := by rw [h0, map_zero, mul_zero]
    have hd0 : d ≠ 0 := fun h => hi1 (sub_eq_zero.1 (congrFun h i1))
    have hlt : s d < s c := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i0, by simpa using hi0, ?_⟩
        simp [d, hc'1]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hci
        apply hi
        simp [d, (hc'0 i).2 hci]
    have := Nat.find_min' hex ⟨d, hdR, hd0, rfl⟩
    omega
  let e : ι → L := fun i => ⟨c' i, hfix _ fun σ hσ => hfixd σ hσ i⟩
  have he : ∑ i, e i • g i = 0 := by
    have : ∀ i, e i • g i = c' i • g i := fun i => by
      rw [← algebraMap_smul Ω (e i) (g i)]; rfl
    simp only [this]
    funext z
    simpa [Finset.sum_apply] using h0 z
  have := (Fintype.linearIndependent_iff.1 hli) e he i0
  have h1 : (e i0 : Ω) = 1 := hc'1
  rw [this] at h1
  exact zero_ne_one h1

end LinearIndependenceDescent

end PadicSections.G.ThetaVarieties
