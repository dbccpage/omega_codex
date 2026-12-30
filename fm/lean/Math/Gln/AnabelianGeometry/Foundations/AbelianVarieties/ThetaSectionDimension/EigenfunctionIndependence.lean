import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

theorem eigenfunctions_eq_zero_of_sum_eq_zero {M Ω ι : Type} [AddCommGroup M] [Field Ω] (G : Set M) (μ : M → M → Ω)
    (hμ : ∀ t ∈ G, ∀ X, μ t X ≠ 0) (e : ι → M → Ω)
    (he : ∀ x x', x ≠ x' → ∃ t ∈ G, e x t ≠ e x' t) (S : Finset ι) :
    ∀ g : ι → M → Ω, (∀ x, ∀ t ∈ G, ∀ X, g x (X + t) = e x t * μ t X * g x X) →
      ∑ x ∈ S, g x = 0 → ∀ x ∈ S, g x = 0 := by
  induction S using Finset.induction_on with
  | empty => intro g _ _ x hx; simp at hx
  | insert x0 S' hx0 ih =>
    intro g hg hS
    rw [Finset.sum_insert hx0] at hS
    have hpt : ∀ X, g x0 X + ∑ x ∈ S', g x X = 0 := by
      intro X; have := congrFun hS X; simpa [Finset.sum_apply] using this
    have hS' : ∀ x1 ∈ S', g x1 = 0 := by
      intro x1 hx1
      have hne : x1 ≠ x0 := fun h => hx0 (h ▸ hx1)
      obtain ⟨t, ht, hte⟩ := he x1 x0 hne
      let g' : ι → M → Ω := fun x X => (e x t - e x0 t) * g x X
      have hg' : ∀ x, ∀ t' ∈ G, ∀ X, g' x (X + t') = e x t' * μ t' X * g' x X := by
        intro x t' ht' X
        simp only [g']
        rw [hg x t' ht' X]; ring
      have hsum : ∑ x ∈ S', g' x = 0 := by
        funext X
        rw [Finset.sum_apply]
        simp only [g', Pi.zero_apply]
        have h1 := hpt (X + t)
        simp only [hg _ t ht X] at h1
        have h2 : e x0 t * g x0 X + ∑ x ∈ S', e x t * g x X = 0 := by
          have hm := hμ t ht X
          have : μ t X * (e x0 t * g x0 X + ∑ x ∈ S', e x t * g x X) = 0 := by
            rw [mul_add, Finset.mul_sum]
            rw [← h1]; congr 1
            · ring
            · apply Finset.sum_congr rfl; intro x _; ring
          exact (mul_eq_zero.1 this).resolve_left hm
        have h3 := hpt X
        have : ∑ x ∈ S', (e x t - e x0 t) * g x X =
            (∑ x ∈ S', e x t * g x X) - e x0 t * ∑ x ∈ S', g x X := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro x _; ring
        rw [this]
        have e4 : ∑ x ∈ S', g x X = -g x0 X := by linear_combination h3
        rw [e4]; linear_combination h2
      have h5 := ih g' hg' hsum x1 hx1
      funext X
      have := congrFun h5 X
      simp only [g', Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hte)
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · funext X
      have := hpt X
      rw [Finset.sum_eq_zero (fun x hx => by rw [hS' x hx]; rfl)] at this
      simpa using this
    · exact hS' x hx

end PadicSections.G.Mv
