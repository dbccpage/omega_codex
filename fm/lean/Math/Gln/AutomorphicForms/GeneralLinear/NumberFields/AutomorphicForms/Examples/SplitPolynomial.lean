import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SharpBoundStatement

open Polynomial

noncomputable section
namespace GeneralLinearForms.Examples₂
namespace Poly

theorem poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) : (poly R n).map f = poly S n := by
  simp [poly, Polynomial.map_prod, map_ofNat]

theorem monic_deg (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) : (poly R n).Monic ∧ (poly R n).natDegree = n + 1 := by
  have h1 : (X + 2 : R[X]).Monic := monic_X_add_C (2 : R)
  have d1 : (X + 2 : R[X]).natDegree = 1 := natDegree_X_add_C (2 : R)
  have h2 : (∏ i ∈ Finset.range n, (X - C (18 * ((i : R) + 1)))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have d2 : (∏ i ∈ Finset.range n, (X - C (18 * ((i : R) + 1)))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C]; simp
  have h3 := h1.mul h2
  have d3 := h1.natDegree_mul h2
  rw [d1, d2] at d3
  have e : (6 : R[X]) = C 6 := rfl
  unfold poly
  rw [e]
  refine ⟨h3.add_of_left (degree_C_le.trans_lt ?_), ?_⟩
  · rw [degree_eq_natDegree h3.ne_zero, d3]; exact_mod_cast (by omega : 0 < 1 + n)
  · rw [natDegree_add_C, d3]; omega

theorem coeff_zero (R : Type) [CommRing R] {n : ℕ} (hn : 1 ≤ n) : ∃ t : R, (poly R n).coeff 0 = 36 * t + 6 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨-((m : R) + 1) * ∏ i ∈ Finset.range m, (-(18 * ((i : R) + 1))), ?_⟩
  rw [coeff_zero_eq_eval_zero]
  simp only [poly, eval_add, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_ofNat, Finset.prod_range_succ, zero_sub]
  ring

theorem mod_eighteen (R : Type) [CommRing R] (h : (6 : R) = 0) (n : ℕ) : poly R n = (X + 2) * X ^ n := by
  have h' : (18 : R) = 0 := by linear_combination 3 * h
  have e : (6 : R[X]) = C 6 := rfl
  simp [poly, h', e, h]

theorem eisenstein {R k : Type} [CommRing R] [IsDomain R] [Field k] (π : R →+* k) {f : R[X]} {d : ℕ} (hd : 0 < d) (hm : f.Monic)
    (hf : f.map π = X ^ d) (h0 : f.coeff 0 ∉ RingHom.ker π ^ 2) : Irreducible f := by
  have hdeg : f.degree = d := by rw [← hm.degree_map π, hf, degree_X_pow]
  refine irreducible_of_eisenstein_criterion (RingHom.ker_isPrime π) ?_ ?_ ?_ h0 hm.isPrimitive
  · rw [hm.leadingCoeff]; simp
  · intro j hj
    rw [hdeg] at hj
    have hj' : j < d := by exact_mod_cast hj
    rw [RingHom.mem_ker, ← coeff_map, hf, coeff_X_pow, ite_eq_right hj'.ne]
  · rw [hdeg]; exact_mod_cast hd

theorem irr_rat {n : ℕ} (hn : 1 ≤ n) : Irreducible (poly ℚ n) := by
  have hm := (monic_deg ℤ n).1
  rw [← poly_map (algebraMap ℤ ℚ), ← hm.irreducible_iff_irreducible_map_fraction_map]
  refine eisenstein (Int.castRingHom (ZMod 2)) (d := n + 1) (by omega) hm ?_ ?_
  · rw [poly_map, mod_eighteen _ (by decide)]
    have : (2 : (ZMod 2)[X]) = 0 := by
      have e : (2 : (ZMod 2)[X]) = C 2 := rfl
      rw [e, show (2 : ZMod 2) = 0 by decide, C_0]
    rw [this]; ring
  · obtain ⟨t, ht⟩ := coeff_zero ℤ hn
    rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ht]
    omega

theorem three_adic {n : ℕ} (hn : 1 ≤ n) : ∃ (u : ℚ_[3]) (Q : ℚ_[3][X]), poly ℚ_[3] n = (X - C u) * Q ∧ Irreducible Q := by
  let π : ℤ_[3] →+* ZMod 3 := PadicInt.toZMod
  have hker : ∀ x : ℤ_[3], π x = 0 ↔ ‖x‖ < 1 := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  have hm := (monic_deg ℤ_[3] n).1
  have hmod : (poly ℤ_[3] n).map π = (X + 2) * X ^ n := by rw [poly_map, mod_eighteen _ (by decide)]
  have hev : ∀ (g : ℤ_[3][X]), π (aeval (-2 : ℤ_[3]) g) = (g.map π).eval (-2) := fun g => by
    have : (-2 : ZMod 3) = π (-2) := by simp [map_ofNat]
    rw [this, eval_map, eval₂_hom, coe_aeval_eq_eval]
  have h1 : ‖aeval (-2 : ℤ_[3]) (poly ℤ_[3] n)‖ < 1 := by
    rw [← hker, hev, hmod]; simp
  have h2 : ‖aeval (-2 : ℤ_[3]) (derivative (poly ℤ_[3] n))‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 ?_)
    rw [← hker, hev, ← derivative_map, hmod]
    have : (2 : ZMod 3) ≠ 0 := by decide
    simp [this]
  obtain ⟨u, hu, hu2, -⟩ := hensels_lemma (F := poly ℤ_[3] n) (a := -2) (by rw [h2]; simpa using h1)
  rw [h2, ← hker, map_sub, sub_eq_zero] at hu2
  have hroot : (poly ℤ_[3] n).IsRoot u := by simpa [coe_aeval_eq_eval] using hu
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 hroot
  have hQm : Q.Monic := (monic_X_sub_C u).of_mul_monic_left (hQ ▸ hm)
  refine ⟨algebraMap ℤ_[3] ℚ_[3] u, Q.map (algebraMap _ _), ?_, ?_⟩
  · rw [← poly_map (algebraMap ℤ_[3] ℚ_[3]), hQ]; simp
  · rw [← hQm.irreducible_iff_irreducible_map_fraction_map]
    refine eisenstein π (d := n) hn hQm ?_ ?_
    · have h := hmod
      rw [hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, hu2] at h
      have e : (X - C (π (-2)) : (ZMod 3)[X]) = X + 2 := by simp [map_ofNat]
      rw [← e] at h
      exact mul_left_cancel₀ (X_sub_C_ne_zero _) h
    · obtain ⟨t, ht⟩ := coeff_zero ℤ_[3] hn
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rintro ⟨s, hs⟩
      rw [hQ, mul_coeff_zero, hs] at ht
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, Nat.cast_ofNat] at ht
      have h3 : (3 : ℤ_[3]) * (2 + 3 * (4 * t + u * s)) = 0 := by linear_combination -ht
      have h4 := (mul_eq_zero.1 h3).resolve_left (by norm_num)
      have h5 := congrArg π h4
      simp only [map_add, map_mul, map_ofNat, map_zero, show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero] at h5
      exact absurd h5 (by decide)

def pt (i : ℕ) : ℝ := if i = 0 then -2 else 18 * i

theorem pt_far {i j : ℕ} (h : i ≠ j) : 18 ≤ |pt i - pt j| := by
  wlog hij : j < i generalizing i j
  · rw [abs_sub_comm]; exact this h.symm (by omega)
  have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine le_trans ?_ (le_abs_self _)
  unfold pt
  rw [ite_eq_right (by omega)]
  split_ifs <;> linarith

theorem eval_real (n : ℕ) (x : ℝ) : (poly ℝ n).eval x = ∏ i ∈ Finset.range (n + 1), (x - pt i) + 6 := by
  rw [Finset.prod_range_succ']
  simp [poly, eval_prod, pt, mul_comm]

theorem root_near {n : ℕ} (hn : 1 ≤ n) {i : ℕ} (hi : i < n + 1) : ∃ x, |x - pt i| ≤ 1 ∧ (poly ℝ n).IsRoot x := by
  set s := (Finset.range (n + 1)).erase i with hs
  have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.2 hi
  have hc : s.card = n := by rw [hs, Finset.card_erase_of_mem hmem]; simp
  have hfar : ∀ j ∈ s, 18 ≤ |pt i - pt j| := fun j hj => pt_far (Finset.ne_of_mem_erase hj).symm
  have big : ∀ e : ℝ, |e| = 1 → 17 ≤ |∏ j ∈ s, (pt i + e - pt j)| := fun e he => by
    rw [Finset.abs_prod]
    calc (17 : ℝ) ≤ 17 ^ n := le_self_pow₀ (by norm_num) (by omega)
      _ = ∏ _j ∈ s, (17 : ℝ) := by rw [Finset.prod_const, hc]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j hj => by
        have h1 := hfar j hj
        have h2 := abs_sub (pt i + e - pt j) e
        rw [show pt i + e - pt j - e = pt i - pt j by ring, he] at h2
        linarith
  have sgn : 0 < (∏ j ∈ s, (pt i + 1 - pt j)) * ∏ j ∈ s, (pt i + -1 - pt j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj => ?_
    have h1 := hfar j hj
    have h2 := sq_abs (pt i - pt j)
    nlinarith
  have ev : ∀ e : ℝ, (poly ℝ n).eval (pt i + e) = e * ∏ j ∈ s, (pt i + e - pt j) + 6 := fun e => by
    rw [eval_real, ← Finset.mul_prod_erase _ _ hmem]; congr 2; ring
  have bA := big 1 (by simp)
  have bB := big (-1) (by simp)
  have eA := ev 1
  have eB := ev (-1)
  generalize (∏ j ∈ s, (pt i + 1 - pt j)) = A at *
  generalize (∏ j ∈ s, (pt i + -1 - pt j)) = B at *
  have h0 : (0 : ℝ) ∈ Set.uIcc ((poly ℝ n).eval (pt i + -1)) ((poly ℝ n).eval (pt i + 1)) := by
    rw [eA, eB, Set.mem_uIcc]
    rcases le_abs.1 bA with hA | hA <;> rcases le_abs.1 bB with hB | hB
    · left; constructor <;> linarith
    · nlinarith
    · nlinarith
    · right; constructor <;> linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (f := fun x => (poly ℝ n).eval x) (poly ℝ n).continuous.continuousOn h0
  rw [Set.uIcc_of_le (by linarith)] at hx
  exact ⟨x, abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx0⟩

theorem splits_real {n : ℕ} (hn : 1 ≤ n) : (poly ℝ n).Splits := by
  classical
  obtain ⟨hm, hd⟩ := monic_deg ℝ n
  choose x hx hr using fun i : Fin (n + 1) => root_near hn i.2
  have inj : Function.Injective x := fun i j h => by
    by_contra hne
    have h1 := pt_far (Fin.val_ne_of_ne hne)
    have h2 := abs_le.1 (hx i)
    have h3 := abs_le.1 (hx j)
    rw [h] at h2
    rcases le_abs.1 h1 with h4 | h4 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  rw [hd]
  calc n + 1 = (Finset.univ.image x).card := by rw [Finset.card_image_of_injective _ inj]; simp
    _ ≤ (poly ℝ n).roots.toFinset.card := Finset.card_le_card fun y hy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact Multiset.mem_toFinset.2 ((mem_roots hm.ne_zero).2 (hr i))
    _ ≤ _ := Multiset.toFinset_card_le _

end Poly

theorem s_poly : St_poly := fun n hn =>
  ⟨(Poly.monic_deg ℚ n).1, (Poly.monic_deg ℚ n).2, Poly.irr_rat hn, Poly.splits_real hn, Poly.three_adic hn⟩

end GeneralLinearForms.Examples₂
