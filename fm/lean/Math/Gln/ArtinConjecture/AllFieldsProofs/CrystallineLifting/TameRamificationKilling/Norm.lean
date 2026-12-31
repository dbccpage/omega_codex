import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
noncomputable section
namespace ArtinAllFieldsProofs.TameRamificationKillingField
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]


theorem norm_gal (σ : Gal((PadicAlgCl p)/ℚ_[p])) (x : (PadicAlgCl p)) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv σ x]

theorem norm_sub_le_max' (x y : (PadicAlgCl p)) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem norm_gal_sub_le (σ : Gal((PadicAlgCl p)/ℚ_[p])) (x : (PadicAlgCl p)) : ‖σ x - x‖ ≤ ‖x‖ :=
  (norm_sub_le_max' _ _).trans (by rw [norm_gal]; simp)

theorem norm_sum_lt {ι : Type*} (s : Finset ι) (f : ι → (PadicAlgCl p)) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → (PadicAlgCl p)) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem isIntegral (x : (PadicAlgCl p)) : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x

theorem minpoly_coeff_norm_le_one {x : (PadicAlgCl p)} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖(minpoly ℚ_[p] x).coeff n‖ ≤ 1 := by
  have hm : (minpoly ℚ_[p] x).Monic := minpoly.monic (isIntegral x)
  rw [← PadicAlgCl.spectralNorm_eq] at hx
  exact (spectralValue_le_one_iff hm).1 hx n

theorem norm_multiset_prod_const (s : Multiset (PadicAlgCl p)) (a : ℝ) (h : ∀ y ∈ s, ‖y‖ = a) :
    ‖s.prod‖ = a ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.prod_cons, norm_mul, h b (Multiset.mem_cons_self b s),
      ih fun y hy => h y (Multiset.mem_cons_of_mem hy), Multiset.card_cons, pow_succ, mul_comm]

theorem norm_root_minpoly {x y : (PadicAlgCl p)} (hy : aeval y (minpoly ℚ_[p] x) = 0) : ‖y‖ = ‖x‖ := by
  have h1 : minpoly ℚ_[p] y = minpoly ℚ_[p] x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (isIntegral x)) hy
      (minpoly.monic (isIntegral x))).symm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ_[p]) (PadicAlgCl p)).1 h1
  rw [← hσ]
  exact norm_gal σ x

theorem norm_pow_natDegree (x : (PadicAlgCl p)) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
  set g := minpoly ℚ_[p] x with hg
  have hm : g.Monic := minpoly.monic (isIntegral x)
  set G := g.map (algebraMap ℚ_[p] (PadicAlgCl p)) with hG
  have hGm : G.Monic := hm.map _
  have hs : G.Splits := IsAlgClosed.splits G
  have h0 := Splits.coeff_zero_eq_prod_roots_of_monic hs hGm
  have hroots : ∀ y ∈ G.roots, ‖y‖ = ‖x‖ := by
    intro y hy
    apply norm_root_minpoly
    have := (mem_roots (hGm.ne_zero)).1 hy
    rwa [IsRoot, hG, eval_map_algebraMap] at this
  have hcard : Multiset.card G.roots = g.natDegree := by
    rw [← Splits.natDegree_eq_card_roots hs, hG, natDegree_map]
  have h2 : G.coeff 0 = algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff 0) := by rw [hG, coeff_map]
  have h3 := congrArg norm h0
  rw [h2, norm_algebraMap', norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_multiset_prod_const _ _ hroots, hcard] at h3
  exact h3.symm

theorem norm_pow_natDegree_zpow {x : (PadicAlgCl p)} (hx : x ≠ 0) :
    ∃ v : ℤ, ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = (p : ℝ) ^ (-v) := by
  rw [norm_pow_natDegree]
  exact ⟨_, Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero (isIntegral x) hx)⟩

theorem norm_natCast_eq_one {n : ℕ} (h : p.Coprime n) : ‖(n : (PadicAlgCl p))‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h]

theorem norm_natCast_le_one (n : ℕ) : ‖(n : (PadicAlgCl p))‖ ≤ 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

theorem norm_p : ‖(p : (PadicAlgCl p))‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

theorem norm_sub_one_lt_of_pow {z : (PadicAlgCl p)} (hz : ‖z‖ ≤ 1) (h : ‖z ^ p - 1‖ < 1) : ‖z - 1‖ < 1 := by
  have hp' := hp.out
  obtain ⟨S, hS⟩ : ∃ S : (PadicAlgCl p), (z - 1 + 1) ^ p = (z - 1) ^ p + 1 ^ p + (p : (PadicAlgCl p)) * S ∧ ‖S‖ ≤ 1 := by
    refine ⟨(z - 1) * 1 * ∑ k ∈ Finset.Ioo 0 p, (z - 1) ^ (k - 1) * 1 ^ (p - k - 1) * ((p.choose k / p : ℕ) : (PadicAlgCl p)), ?_, ?_⟩
    · rw [add_pow_prime_eq hp']; ring
    · have hz1 : ‖z - 1‖ ≤ 1 := (norm_sub_le_max' z 1).trans (max_le hz (by simp))
      rw [norm_mul, norm_mul, norm_one, mul_one]
      refine mul_le_one₀ hz1 (norm_nonneg _) (norm_sum_le _ _ zero_le_one fun k _ => ?_)
      rw [one_pow, mul_one, norm_mul, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz1) (norm_nonneg _) (norm_natCast_le_one _)
  obtain ⟨hS1, hS2⟩ := hS
  simp only [sub_add_cancel, one_pow] at hS1
  have h4 : (z - 1) ^ p = (z ^ p - 1) - (p : (PadicAlgCl p)) * S := by rw [hS1]; ring
  have h5 : ‖(z - 1) ^ p‖ < 1 := by
    rw [h4]
    refine lt_of_le_of_lt (norm_sub_le_max' _ _) (max_lt h ?_)
    rw [norm_mul, norm_p]
    calc (p : ℝ)⁻¹ * ‖S‖ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp'.one_lt)
  rw [norm_pow] at h5
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp'.ne_zero).1 h5

theorem norm_sub_one_lt_of_pow_pow {z : (PadicAlgCl p)} (hz : ‖z‖ ≤ 1) (s : ℕ) (h : ‖z ^ p ^ s - 1‖ < 1) : ‖z - 1‖ < 1 := by
  induction s generalizing z with
  | zero => simpa using h
  | succ s ih =>
    apply ih hz
    apply norm_sub_one_lt_of_pow (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)
    rwa [← pow_mul, ← pow_succ]

end ArtinAllFieldsProofs.TameRamificationKillingField
