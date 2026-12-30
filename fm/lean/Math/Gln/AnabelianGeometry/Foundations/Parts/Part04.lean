import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem integerVector_apply {ι V : Type} [Fintype ι] (key : ι → V) (hk : Function.Injective key)
    (c : ι → ℤ) (t : ι) : (∑ u, Finsupp.single (key u) (c u)) (key t) = c t := by
  rw [Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h; exact hb (hk h)
  · intro h; exact absurd (Finset.mem_univ t) h

theorem integerVector_support {ι V : Type} [Fintype ι] (key : ι → V) (hk : Function.Injective key)
    (c : ι → ℤ) (hc : ∀ t, c t ≠ 0) :
    (∑ u, Finsupp.single (key u) (c u)).support = Finset.univ.map ⟨key, hk⟩ := by
  ext v
  simp only [Finsupp.mem_support_iff, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · intro hv
    by_contra hne
    push Not at hne
    apply hv
    rw [Finsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro b _
    rw [Finsupp.single_apply, if_neg (hne b)]
  · rintro ⟨t, rfl⟩
    rw [integerVector_apply key hk c t]; exact hc t

theorem prod_sum_single_of_injective {ι V Ω : Type} [Fintype ι] [CommMonoid Ω] (key : ι → V)
    (hk : Function.Injective key) (c : ι → ℤ) (hc : ∀ t, c t ≠ 0) (F : V → ℤ → Ω) :
    (∑ u, Finsupp.single (key u) (c u)).prod F = ∏ t, F (key t) (c t) := by
  unfold Finsupp.prod
  rw [integerVector_support key hk c hc, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro t _
  simp only [Function.Embedding.coeFn_mk]
  rw [integerVector_apply key hk c t]

theorem prod_filter_neg_sum_single_of_injective {ι V Ω : Type} [Fintype ι] [CommMonoid Ω] (key : ι → V)
    (hk : Function.Injective key) (c : ι → ℤ) (hc : ∀ t, c t ≠ 0) (G : V → Ω) :
    (∏ v ∈ (∑ u, Finsupp.single (key u) (c u)).support with
        (∑ u, Finsupp.single (key u) (c u)) v < 0, G v) =
      ∏ t with c t < 0, G (key t) := by
  rw [integerVector_support key hk c hc, Finset.filter_map, Finset.prod_map]
  apply Finset.prod_congr
  · ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Function.Embedding.coeFn_mk]
    rw [integerVector_apply key hk c t]
  · intro t _; rfl

theorem integerVector_sum {ι V : Type} [Fintype ι] (key : ι → V) (c : ι → ℤ) (φ : V → ℤ) :
    ((∑ u, Finsupp.single (key u) (c u)).sum fun v n => n * φ v) = ∑ t, c t * φ (key t) := by
  rw [← Finsupp.sum_finsetSum_index (fun v => by simp) (fun v a b => by ring)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finsupp.sum_single_index]; simp

end PadicSections.G.Mv
