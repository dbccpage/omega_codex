import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.CoefficientVanishing
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
theorem exists_eq_map_of_powerSums_mem_range {F L : Type} [Field F] [IsAlgClosed F] [Field L] [CharZero L] (j : F →+* L) (B : Multiset L) (t₀ : ℕ)
    (h : ∀ t, t₀ ≤ t → ∃ y, j y = (B.map (· ^ t)).sum) : ∃ B' : Multiset F, B = B'.map j := by
  letI := j.toAlgebra
  choose! y hy using h
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap F L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have φ1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  set p : L[X] := ∏ x ∈ B.toFinset, (X - C x) with hp
  have pm : p.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have key : ∀ (c : ℕ → L) t, t₀ ≤ t → ∑ k ∈ Finset.range (p.natDegree + 1), y (t + k) • c k =
      ∑ x ∈ B.toFinset, (B.count x : L) * (∑ k ∈ Finset.range (p.natDegree + 1), c k * x ^ k) * x ^ t := by
    intro c t ht
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, show algebraMap F L (y (t + k)) = _ from hy (t + k) (by omega), Finset.sum_multiset_map_count, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [nsmul_eq_mul]; ring
  have hb : ∀ b ∈ B, ∃ a, j a = b := by
    intro b hb
    by_cases b0 : b = 0
    · exact ⟨0, by simp [b0]⟩
    have := e1_one B.toFinset (fun x => (B.count x : L) * (∑ k ∈ Finset.range (p.natDegree + 1), j (φ (p.coeff k)) * x ^ k) * x ^ t₀) id (fun n _ => by
      have h1 := key p.coeff (t₀ + n) (by omega)
      rw [Finset.sum_eq_zero (s := B.toFinset) fun x hx => by
        rw [← eval_eq_sum_range, hp, eval_prod, Finset.prod_eq_zero hx (by simp)]; simp] at h1
      have h2 := congrArg (fun w => j (φ w)) h1
      simp only [map_sum, map_smul, smul_eq_mul, map_mul, map_zero] at h2
      have h3 := key (fun k => j (φ (p.coeff k))) (t₀ + n) (by omega)
      simp only [id, mul_assoc, ← pow_add] at h3 ⊢
      rw [← h3, ← h2]; rfl) b (by simpa using hb) fun k _ e => e
    have := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ b0))).resolve_left (by simpa using hb)
    have ha : IsAlgebraic F b := ⟨∑ k ∈ Finset.range (p.natDegree + 1), monomial k (φ (p.coeff k)), fun e => by
      have := congrArg (coeff · p.natDegree) e
      simp [coeff_monomial, pm.coeff_natDegree, φ1] at this, by rw [map_sum]; simp only [aeval_monomial]; exact this⟩
    exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible ha.isIntegral))
  choose! a ha using hb
  exact ⟨B.map a, by rw [Multiset.map_map, Multiset.map_congr (f := j ∘ a) (g := id) rfl ha, Multiset.map_id]⟩
theorem eq_or_eq_of_isOfFinOrder_ratio {Γ σ : Type} [CommGroup Γ] [Fintype σ] (x : σ → Γ) (h : ∀ u : σ → ℤ, ∑ p, |u p| ≤ 4 → u ≠ 0 → ¬ IsOfFinOrder (∏ p, x p ^ u p))
    (p q r s : σ) (o : IsOfFinOrder (x p * x s / x q / x r)) : p = q ∨ p = r := by
  by_contra! c
  have e : ∀ p, ∏ a, x a ^ (Pi.single p 1 : σ → ℤ) a = x p := fun p => by
    rw [Finset.prod_eq_single p] <;> simp +contextual
  have e' : ∀ p, ∑ a, |(Pi.single p 1 : σ → ℤ) a| = 1 := fun p => by
    rw [Finset.sum_eq_single p] <;> simp +contextual
  refine h (Pi.single p 1 + Pi.single s 1 - Pi.single q 1 - Pi.single r 1) ?_ (fun z => ?_) ?_
  · refine (Finset.sum_le_sum fun a _ => (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)).trans ?_
    simp only [Finset.sum_add_distrib, e']; norm_num
  · have := congrFun z p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, c.1, c.2, Pi.zero_apply] at this
    split_ifs at this <;> omega
  · simpa only [Pi.add_apply, Pi.sub_apply, zpow_add, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, e, div_eq_mul_inv] using o
theorem powerSums_not_proportional {F L ι : Type} [Field F] [Field L] [Finite ι] (j : F →+* L) (D : ι → ℕ) (hD : ∀ i, 2 ≤ D i) (x y : (i : ι) → Fin (D i) → Fˣ)
    (h : ∀ i a b c d, IsOfFinOrder (x i a * y i c / x i b / y i d) → a = b) (α β : L) (hα : α ≠ 0) (o : ℕ → ι) (t₀ : ℕ)
    (H : ∀ t, t₀ ≤ t → α ^ t * ∑ a, j (x (o t) a) ^ t = β ^ t * ∑ a, j (y (o t) a) ^ t) : False := by
  have := Fintype.ofFinite ι
  obtain ⟨d, hd, b, i, hc⟩ := Combinatorics.exists_mono_homothetic_copy (Finset.range (∑ i, 2 * D i + 1)) fun n => o (t₀ + n)
  have fin : ∀ u : Fˣ, j u ^ d = 1 → IsOfFinOrder u := fun u e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨d, hd, Units.ext (j.injective (by simpa using e))⟩
  have n0 : ∀ u : Fˣ, j u ≠ 0 := fun u => by simp
  have m : ∀ a, ∃ c, (α * j (x i a)) ^ d = (β * j (y i c)) ^ d := by
    intro a
    by_contra! hne
    have := e1_one Finset.univ (Sum.elim (fun a => (α * j (x i a)) ^ (t₀ + b)) fun c => -(β * j (y i c)) ^ (t₀ + b))
      (Sum.elim (fun a => (α * j (x i a)) ^ d) fun c => (β * j (y i c)) ^ d) (fun n hn => by
        have e := H (t₀ + (d • n + b)) (by omega)
        rw [hc n (Finset.mem_range.2 (Nat.lt_succ_of_le (hn.trans (le_trans (by simp [two_mul]) (Finset.single_le_sum (f := fun i => 2 * D i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))))] at e
        rw [← sub_eq_zero, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib] at e
        rw [Fintype.sum_sum_type, ← e]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul]; ring) (.inl a) (Finset.mem_univ _) (by
        rintro (k | k) - e
        · simp only [Sum.elim_inl, mul_pow, mul_right_inj' (pow_ne_zero _ hα)] at e
          rw [h i k a k k (fin _ (by simp [div_pow, mul_pow, e]))]
        · exact absurd e.symm (hne k))
    simp [hα] at this
  obtain ⟨c, e1⟩ := m ⟨0, by have := hD i; omega⟩
  obtain ⟨c', e2⟩ := m ⟨1, hD i⟩
  have := h i ⟨0, by have := hD i; omega⟩ ⟨1, hD i⟩ c' c (fin _ (by
    simp only [Units.val_div_eq_div_val, Units.val_mul, map_div₀, map_mul, div_pow, mul_pow] at e1 e2 ⊢
    rw [div_div, div_eq_one_iff_eq (by simp), ← mul_right_inj' (pow_ne_zero d hα), ← mul_assoc, ← mul_assoc, e1, e2]; ring))
  simp at this
end PadicSections.G.FunctionFieldLanglands
