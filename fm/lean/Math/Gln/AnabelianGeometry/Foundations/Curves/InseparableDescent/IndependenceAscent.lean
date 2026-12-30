import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.IteratedDerivationPower

noncomputable section

open Classical

namespace PadicSections.G.DerivationIndependenceLift

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.DerivationIterateRules

variable {k R ι : Type} [Field k] [Field R] [Algebra k R]

theorem d_sum {S : Subfield R} {d : R → R} (h : DerOn S d) {n : ℕ} (f : Fin n → R)
    (hf : ∀ j, f j ∈ S) (T : Finset (Fin n)) : d (∑ j ∈ T, f j) = ∑ j ∈ T, d (f j) := by
  induction T using Finset.induction_on with
  | empty => simpa using derOn_zero h
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (h _ (hf a) _ (S.sum_mem fun j _ => hf j)).2.1, ih]

theorem indep_up (L L' : Subfield k) (δ : ι → R → R) (F₁ : Subfield R) (hD : ∀ i, DerOn F₁ (δ i))
    (hLF : ∀ c ∈ L, algebraMap k R c ∈ F₁)
    (hδL : ∀ i, ∀ c ∈ L, ∃ c' ∈ L, δ i (algebraMap k R c) = algebraMap k R c')
    (hker : ∀ c ∈ L, (∀ i, δ i (algebraMap k R c) = 0) → c ∈ L')
    (n : ℕ) (y : Fin n → R) (hy : ∀ j, y j ∈ F₁) (hy0 : ∀ i j, δ i (y j) = 0)
    (hind : ∀ c : Fin n → k, (∀ j, c j ∈ L') → ∑ j, c j • y j = 0 → ∀ j, c j = 0) :
    ∀ c : Fin n → k, (∀ j, c j ∈ L) → ∑ j, c j • y j = 0 → ∀ j, c j = 0 := by
  suffices H : ∀ m : ℕ, ∀ c : Fin n → k, (∀ j, c j ∈ L) → ∑ j, c j • y j = 0 →
      (Finset.univ.filter (fun j => c j ≠ 0)).card ≤ m → ∀ j, c j = 0 from
    fun c hc hr => H _ c hc hr le_rfl
  intro m
  induction m with
  | zero =>
    intro c _ _ hcard j
    by_contra hj
    have : j ∈ Finset.univ.filter (fun j => c j ≠ 0) := by simp [hj]
    rw [Nat.le_zero, Finset.card_eq_zero] at hcard
    rw [hcard] at this
    exact Finset.notMem_empty j this
  | succ m ih =>
    intro c hc hrel hcard
    by_contra hne
    push Not at hne
    obtain ⟨l₀, hl₀⟩ := hne
    set c' : Fin n → k := fun j => c j / c l₀ with hc'def
    have hc' : ∀ j, c' j ∈ L := fun j => L.div_mem (hc j) (hc l₀)
    have hrel' : ∑ j, c' j • y j = 0 := by
      have : ∑ j, c' j • y j = (c l₀)⁻¹ • ∑ j, c j • y j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, hc'def]
        simp only [div_eq_inv_mul]
      rw [this, hrel, smul_zero]
    have h1 : c' l₀ = 1 := div_self hl₀
    have hcz : ∀ j, c j = 0 → c' j = 0 := fun j h => by simp [hc'def, h]
    choose d hdL hd using fun i j => hδL i (c' j) (hc' j)
    have hinj := (algebraMap k R).injective
    have hdrel : ∀ i, ∑ j, d i j • y j = 0 := by
      intro i
      have hm : ∀ j, algebraMap k R (c' j) * y j ∈ F₁ := fun j => F₁.mul_mem (hLF _ (hc' j)) (hy j)
      have h0 : δ i (∑ j, algebraMap k R (c' j) * y j) = 0 := by
        rw [show ∑ j, algebraMap k R (c' j) * y j = 0 by
          rw [← hrel']; exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm,
          derOn_zero (hD i)]
      rw [d_sum (hD i) _ hm] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hD i _ (hLF _ (hc' j)) _ (hy j)).2.2, hy0 i j, hd i j, mul_zero, zero_add,
        Algebra.smul_def, mul_comm]
    have hdz : ∀ i j, d i j = 0 := by
      intro i
      refine ih (d i) (hdL i) (hdrel i) ?_
      have hsub : Finset.univ.filter (fun j => d i j ≠ 0) ⊆
          (Finset.univ.filter (fun j => c j ≠ 0)).erase l₀ := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro rfl
          apply hj
          apply hinj
          rw [← hd i j, h1, map_one, map_zero, derOn_one (hD i)]
        · intro hcj
          apply hj
          apply hinj
          rw [← hd i j, hcz j hcj, map_zero, derOn_zero (hD i)]
      have hmem : l₀ ∈ Finset.univ.filter (fun j => c j ≠ 0) := by simp [hl₀]
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at this
      omega
    have hL' : ∀ j, c' j ∈ L' := fun j => hker _ (hc' j) fun i => by rw [hd i j, hdz i j, map_zero]
    have := hind c' hL' hrel' l₀
    rw [h1] at this
    exact one_ne_zero this

end PadicSections.G.DerivationIndependenceLift
