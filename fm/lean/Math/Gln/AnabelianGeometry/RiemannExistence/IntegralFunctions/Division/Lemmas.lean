import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Regularity.RestrictionToLines

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

theorem esymm_map_const_mul (s : Multiset ℂ) (c : ℂ) (k : ℕ) :
    (s.map (fun a => c * a)).esymm k = c ^ k * s.esymm k := by
  unfold Multiset.esymm
  rw [Multiset.powersetCard_map, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro t ht
  simp only [Function.comp_apply]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    (Multiset.mem_powersetCard.1 ht).2, Multiset.map_id']

theorem coeff_prod_X_sub_C_scale (s : Multiset ℂ) (c : ℂ) (k : ℕ) :
    ((s.map (fun a => c * a)).map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k =
      c ^ (Multiset.card s - k) * (s.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k := by
  by_cases hk : k ≤ Multiset.card s
  · rw [Multiset.prod_X_sub_C_coeff _ (by rwa [Multiset.card_map]), Multiset.prod_X_sub_C_coeff _ hk,
      Multiset.card_map, esymm_map_const_mul]
    ring
  · push Not at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    · rwa [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    · rwa [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]

theorem root_prod_X_sub_C_of_mem (s : Multiset ℂ) (d : ℕ) (hd : Multiset.card s = d) (r : ℂ) (hr : r ∈ s) :
    r ^ d + ∑ k : Fin d, (s.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k * r ^ (k : ℕ) = 0 := by
  set P := (s.map (fun t => Polynomial.X - Polynomial.C t)).prod with hP
  have h0 : P.eval r = 0 := by
    rw [hP, Polynomial.eval_multiset_prod]
    apply Multiset.prod_eq_zero
    rw [Multiset.map_map]
    exact Multiset.mem_map.2 ⟨r, hr, by simp⟩
  have hdeg : P.natDegree = d := by rw [hP, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hd]
  have hmon : P.coeff d = 1 := by
    have : P.Monic := Polynomial.monic_multiset_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C t)
    rw [← hdeg]; exact this
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hmon, one_mul] at h0
  rw [Fin.sum_univ_eq_sum_range (fun k => P.coeff k * r ^ k) d, add_comm]
  exact h0

theorem scaled_root_prod_X_sub_C_of_mem (s : Multiset ℂ) (d : ℕ) (hd : Multiset.card s = d) (r : ℂ) (hr : r ∈ s) (c : ℂ) :
    (c * r) ^ d + ∑ k : Fin d, c ^ (d - (k : ℕ)) *
      (s.map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k * (c * r) ^ (k : ℕ) = 0 := by
  have := root_prod_X_sub_C_of_mem (s.map (fun a => c * a)) d (by rw [Multiset.card_map, hd]) (c * r)
    (Multiset.mem_map.2 ⟨r, hr, rfl⟩)
  simp only [coeff_prod_X_sub_C_scale, hd] at this
  exact this

theorem exists_div_pow_eq_of_relPrime {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) (D D' : MvPolynomial (Fin n) ℂ)
    (hrel : IsRelPrime D D') (e : ℕ) (num num' : MvPolynomial (Fin n) ℂ) (N N' : ℕ)
    (hw : ∀ w : Fin n → ℂ, eval w h ≠ 0 →
      eval w D' ^ e * (eval w num / eval w h ^ N) = eval w D ^ e * (eval w num' / eval w h ^ N')) :
    ∃ c : MvPolynomial (Fin n) ℂ, ∀ w : Fin n → ℂ, eval w h ≠ 0 → eval w D ≠ 0 →
      eval w num / eval w h ^ N / eval w D ^ e = eval w c / eval w h ^ (N + N') := by
  have hpoly : D' ^ e * (num * h ^ N') = D ^ e * (num' * h ^ N) := by
    apply eq_of_eval_eq_of_eval_ne_zero hh
    intro w hwh
    have := hw w hwh
    have h1 : eval w h ^ N ≠ 0 := pow_ne_zero _ hwh
    have h2 : eval w h ^ N' ≠ 0 := pow_ne_zero _ hwh
    simp only [map_mul, map_pow]
    field_simp at this
    linear_combination this
  have hdvd : D ^ e ∣ num * h ^ N' :=
    (hrel.pow (m := e) (n := e)).dvd_of_dvd_mul_left ⟨num' * h ^ N, hpoly⟩
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c, fun w hwh hwD => ?_⟩
  have hc' : eval w num * eval w h ^ N' = eval w D ^ e * eval w c := by
    have := congrArg (eval w) hc
    simpa only [map_mul, map_pow] using this
  have h1 : eval w h ^ N ≠ 0 := pow_ne_zero _ hwh
  have h2 : eval w h ^ N' ≠ 0 := pow_ne_zero _ hwh
  have h3 : eval w D ^ e ≠ 0 := pow_ne_zero _ hwD
  rw [pow_add]
  field_simp
  linear_combination hc'

theorem dense_eval_ne_zero {n : ℕ} (D : MvPolynomial (Fin n) ℂ) (hD : D ≠ 0) :
    Dense {w : Fin n → ℂ | eval w D ≠ 0} := by
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n → ℂ, eval x0 D ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hD (MvPolynomial.funext (fun x => by rw [hall x, map_zero]))
  intro w0
  set g : Polynomial ℂ := aeval (fun i => Polynomial.C (w0 i) + Polynomial.C (x0 i - w0 i) * Polynomial.X) D
  set L : ℂ → Fin n → ℂ := fun z i => w0 i + (x0 i - w0 i) * z
  have hgL : ∀ z, g.eval z = eval (L z) D := fun z => FibreCard_eval_line D w0 x0 z
  have hL0 : L 0 = w0 := by funext i; simp [L]
  have hL1 : L 1 = x0 := by funext i; simp [L]
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgL 1
    rw [h0, Polynomial.eval_zero, hL1] at this
    exact hx0 this.symm
  have hZ : ({z | g.IsRoot z} : Set ℂ).Countable := (Polynomial.finite_setOfPred_isRoot hg0).countable
  have hdn : Dense ({z | g.IsRoot z}ᶜ : Set ℂ) := hZ.dense_compl ℂ
  have hLc : Continuous L := by
    apply continuous_pi; intro i
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hsub : L '' {z | g.IsRoot z}ᶜ ⊆ {w : Fin n → ℂ | eval w D ≠ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    show eval (L z) D ≠ 0
    rw [← hgL]; exact hz
  apply closure_mono hsub
  apply image_closure_subset_closure_image hLc
  exact ⟨0, hdn.closure_eq ▸ Set.mem_univ _, hL0⟩

end NonPolarizableAndCovers

end
