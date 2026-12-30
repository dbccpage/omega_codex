import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.Statements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pBasis_coeff_mem_place {K F : Type} [Field K] [Field F] [Algebra K F] (V : B.HPlace K F) (τ : F)
    (hτ : B.IsUnif V τ) (p : ℕ) (hp : 0 < p) (a : Fin p → F) (f : F)
    (hf : f = ∑ i, a i ^ p * τ ^ (i : ℕ)) (hfV : f ∈ V.1) : ∀ i, a i ∈ V.1 := by
  have hτ0 : τ ≠ 0 := uniformizer_ne_zero₆ hτ
  have hv0 : 0 < V.1.valuation τ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).2 hτ0)
  have hv1 : V.1.valuation τ < 1 := hτ.1
  have hlt : ∀ i j : Fin p, i < j → a i ≠ 0 → a j ≠ 0 →
      V.1.valuation (a i ^ p * τ ^ (i : ℕ)) ≠ V.1.valuation (a j ^ p * τ ^ (j : ℕ)) := by
    intro i j hij hi hj heq
    have hm : (i : ℕ) + ((j : ℕ) - i) = j := by omega
    have hm0 : 0 < (j : ℕ) - i := by omega
    have hmp : (j : ℕ) - i < p := by omega
    have hvj : V.1.valuation (a j) ≠ 0 := (Valuation.ne_zero_iff _).2 hj
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← hm, pow_add] at heq
    have hvi : V.1.valuation τ ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hv0.ne'
    have h2 : V.1.valuation (a i / a j) ^ p = V.1.valuation τ ^ ((j : ℕ) - i) := by
      rw [map_div₀, div_pow]
      rw [div_eq_iff (pow_ne_zero _ hvj)]
      have := heq
      rw [mul_comm (V.1.valuation τ ^ (i : ℕ)), ← mul_assoc] at this
      have := mul_right_cancel₀ hvi this
      rw [this, mul_comm]
    have h3 : V.1.valuation τ ^ ((j : ℕ) - i) < 1 := pow_lt_one₀ hv0.le hv1 hm0.ne'
    have h4 : V.1.valuation (a i / a j) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      have := one_le_pow₀ (n := p) hc
      rw [h2] at this
      exact absurd h3 (not_lt.mpr this)
    have h5 := hτ.2 _ h4
    have h6 : V.1.valuation (a i / a j) ^ p ≤ V.1.valuation τ ^ p := pow_le_pow_left₀ zero_le h5 p
    rw [h2] at h6
    exact absurd h6 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hv0 hv1 hmp))
  have hdist : ∀ i j : Fin p, i ≠ j → a i ≠ 0 → a j ≠ 0 →
      V.1.valuation (a i ^ p * τ ^ (i : ℕ)) ≠ V.1.valuation (a j ^ p * τ ^ (j : ℕ)) := by
    intro i j hij hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h hi hj
    · exact fun e => hlt j i h hj hi e.symm
  by_contra hbad
  simp only [not_forall] at hbad
  obtain ⟨ib, hib⟩ := hbad
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.1.valuation (a i ^ p * τ ^ (i : ℕ))) Finset.univ_nonempty
  have norms_le_uniformBound : 1 < V.1.valuation (a ib ^ p * τ ^ (ib : ℕ)) := by
    have h1 : 1 < V.1.valuation (a ib) := by
      by_contra hc; exact hib ((V.1.valuation_le_one_iff _).1 (not_lt.mp hc))
    have hne : a ib ≠ 0 := fun h => by rw [h, map_zero] at h1; exact absurd h1 (not_lt.mpr zero_le)
    have h2 := hτ.2 _ (((V.1.valuation).one_lt_val_iff hne).1 h1)
    rw [map_inv₀] at h2
    have h3 : 1 ≤ V.1.valuation (a ib) * V.1.valuation τ := by
      have hva : V.1.valuation (a ib) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
      calc (1 : V.1.ValueGroup) = V.1.valuation (a ib) * (V.1.valuation (a ib))⁻¹ :=
            (mul_inv_cancel₀ hva).symm
        _ ≤ V.1.valuation (a ib) * V.1.valuation τ := mul_le_mul_right h2 _
    have h4 : 1 ≤ V.1.valuation (a ib ^ p * τ ^ (ib : ℕ)) * V.1.valuation τ ^ (p - (ib : ℕ)) := by
      rw [map_mul, map_pow, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ← mul_pow]
      exact one_le_pow₀ h3
    have h5 : V.1.valuation τ ^ (p - (ib : ℕ)) < 1 := pow_lt_one₀ hv0.le hv1 (by omega)
    by_contra hc
    rw [not_lt] at hc
    have h6 : V.1.valuation (a ib ^ p * τ ^ (ib : ℕ)) * V.1.valuation τ ^ (p - (ib : ℕ)) ≤
        V.1.valuation τ ^ (p - (ib : ℕ)) := by
      simpa using mul_le_mul_left hc (V.1.valuation τ ^ (p - (ib : ℕ)))
    exact absurd (lt_of_le_of_lt (h4.trans h6) h5) (lt_irrefl _)
  have hM : 1 < V.1.valuation (a i₀ ^ p * τ ^ (i₀ : ℕ)) := lt_of_lt_of_le norms_le_uniformBound (hi₀ ib (Finset.mem_univ _))
  have hi₀0 : a i₀ ≠ 0 := by
    intro h; rw [h, zero_pow hp.ne', zero_mul, map_zero] at hM; exact absurd hM (not_lt.mpr zero_le)
  have hsum : V.1.valuation f = V.1.valuation (a i₀ ^ p * τ ^ (i₀ : ℕ)) := by
    rw [hf]
    refine Valuation.map_sum_eq_of_lt _ (Finset.mem_univ i₀) fun j hj => ?_
    have hj' : j ≠ i₀ := by simpa using hj
    refine lt_of_le_of_ne (hi₀ j (Finset.mem_univ _)) ?_
    by_cases hj0 : a j = 0
    · rw [hj0, zero_pow hp.ne', zero_mul, map_zero]; exact (zero_lt_one.trans hM).ne
    · exact hdist j i₀ hj' hj0 hi₀0
  have := (V.1.valuation_le_one_iff f).2 hfV
  rw [hsum] at this
  exact absurd hM (not_lt.mpr this)

end PadicSections.G.Mv
