import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.SubstitutionNorm

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable {q : ℕ} [hq : Fact q.Prime] {w : ℕ} {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]

theorem tri {ι β A M : Type} [LinearOrder β] [CommRing A] [CommRing M] (ρ : ι → β) (P : AddSubgroup A) (J : ι → A →+* M) (S : Finset ι)
    (h : ∀ d ∈ S, ∀ y, ∃ p ∈ P, J d p = y ∧ ∀ d', d' ≠ d → ρ d' ≤ ρ d → J d' p = 0) (y : ι → M) : ∃ p ∈ P, ∀ d ∈ S, J d p = y d := by
  classical
  induction S using Finset.induction_on_max_value ρ with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert a s ha hm ih =>
    obtain ⟨p, hp, h1⟩ := ih fun d hd => h d (Finset.mem_insert_of_mem hd)
    obtain ⟨p', hp', h2, h3⟩ := h a (Finset.mem_insert_self _ _) (y a - J a p)
    refine ⟨p + p', add_mem hp hp', fun d hd => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · rw [map_add, h2, add_sub_cancel]
    · rw [map_add, h1 d hd, h3 d (fun e => ha (e ▸ hd)) (hm d hd), add_zero]

omit hq [Fintype σ] [DecidableEq σ] in
theorem mem_powerIdeal_iff_coeff_eq_zero (p : Pu w σ R) : p ∈ a0 q w σ R ↔ ∀ m : σ × Fin w →₀ ℕ, (∀ x, m x < q ^ (w - 1 - x.2)) → p.coeff m = 0 := by
  have : (Set.range fun x : σ × Fin w => (X x ^ q ^ (w - 1 - x.2) : Pu w σ R)) =
      (fun s => monomial s (1 : R)) '' Set.range fun x : σ × Fin w => Finsupp.single x (q ^ (w - 1 - x.2)) := by
    rw [← Set.range_comp]
    exact congrArg _ (funext fun x => X_pow_eq_monomial)
  rw [a0, this, mem_ideal_span_monomial_image]
  refine forall_congr' fun m => ?_
  rw [mem_support_iff, Set.exists_range_iff, not_imp_comm, not_exists]
  simp only [Finsupp.single_le_iff, not_le]
omit hq [Fintype σ] [DecidableEq σ] in
theorem X_pow_mem_powerIdeal (x : σ × Fin w) : (X x ^ q ^ (w - 1 - x.2) : Pu w σ R) ∈ a0 q w σ R := Ideal.subset_span ⟨x, rfl⟩
omit hq [Fintype σ] [DecidableEq σ] in
theorem wt_mul (x : σ × Fin w) : q ^ (w - 1 - x.2) * wt q w x = q ^ (w - 1) := by
  have := x.2.2
  rw [wt, ← pow_add, Nat.sub_add_cancel (by omega)]
omit hq [DecidableEq σ] in
theorem weight_eq (m : σ × Fin w →₀ ℕ) : Finsupp.weight (wt q w) m = ∑ x, m x * wt q w x := by
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_fintype m (fun i c => c • wt q w i) fun _ => zero_smul _ _
omit hq in
theorem exists_weightedDegree_sub_mem_powerIdeal (y : Pu w σ R) : ∃ r ∈ weightedDegreeSubgroup R (wt q w) (card σ * w * q ^ (w - 1)), y - r ∈ a0 q w σ R := by
  induction y using MvPolynomial.induction_on' with
  | monomial m a =>
    by_cases h : ∀ x, m x < q ^ (w - 1 - x.2)
    · refine ⟨_, (isFiltration_weightedDegreeSubgroup _).1 ?_ (monomial_mem_weightedDegreeSubgroup _ m a), by rw [sub_self]; exact zero_mem _⟩
      rw [weight_eq]
      refine (Finset.sum_le_card_nsmul _ _ (q ^ (w - 1)) fun x _ => ?_).trans (by simp)
      rw [← wt_mul x]
      exact Nat.mul_le_mul_right _ (h x).le
    · refine ⟨0, zero_mem _, (mem_powerIdeal_iff_coeff_eq_zero _).2 fun m' hm => ?_⟩
      rw [sub_zero, coeff_monomial, if_neg]
      rintro rfl
      exact h hm
  | add p p' h h' =>
    obtain ⟨r, h1, h2⟩ := h
    obtain ⟨r', h3, h4⟩ := h'
    exact ⟨r + r', add_mem h1 h3, by rw [add_sub_add_comm]; exact add_mem h2 h4⟩
omit hq [Fintype σ] [DecidableEq σ] in
theorem a0_unit (p : Pu w σ R) (h : IsUnit (MvPolynomial.constantCoeff p)) : IsUnit (Ideal.Quotient.mk (a0 q w σ R) p) := by
  have key : ∀ p : Pu w σ R, IsNilpotent (Ideal.Quotient.mk (a0 q w σ R) (p - C (MvPolynomial.constantCoeff p))) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [constantCoeff_C, sub_self, map_zero]; exact IsNilpotent.zero
    | add p p' h h' => rw [map_add, map_add, add_sub_add_comm, map_add]; exact (Commute.all _ _).isNilpotent_add h h'
    | mul_X p x _ =>
      rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
      exact ⟨q ^ (w - 1 - x.2), by rw [← map_pow, mul_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (X_pow_mem_powerIdeal x))⟩
  have := (key p).isUnit_add_right_of_commute ((h.map C).map (Ideal.Quotient.mk (a0 q w σ R))) (Commute.all _ _)
  rwa [← map_add, sub_add_cancel] at this
omit [Fintype σ] [DecidableEq σ] in
theorem gh_nil (e : σ) (l : ℕ) (hl : l < w) : ghostComponent l (UU q w R e) ^ (w * q ^ (w - 1 - l)) ∈ a0 q w σ R := by
  obtain ⟨n, hn⟩ : ∃ n, q ^ (w - 1 - l) = n + 1 := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero _ hq.out.ne_zero)
  rw [ghostComponent_apply, aeval_wittPolynomial]
  refine Ideal.pow_mem_of_pow_mem _ (Ideal.span_le.2 ?_ (Ideal.sum_pow_mem_span_pow _ _ n)) ?_
  · rintro _ ⟨i, hi, rfl⟩
    have hi : i < l + 1 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have := X_pow_mem_powerIdeal (q := q) (R := R) (e, (⟨i, by omega⟩ : Fin w))
    dsimp only at this ⊢
    rw [mul_pow, ← pow_mul (_ : Pu w σ R) (q ^ _), ← hn, ← pow_add, universalWitt_coeff e (by omega : i < w), show l - i + (w - 1 - l) = w - 1 - i by omega]
    exact Ideal.mul_mem_left _ _ this
  · rw [Finset.card_range, hn]
    nlinarith [Nat.mul_le_mul_right n (Nat.succ_le_of_lt hl)]

variable (q w R) in
def sh (v : σ → ℤ) : Pu w σ R →ₐ[R] Pu w σ R := tau q w 1 fun e => (v e : WittVector q R)
theorem sh_sh (v v' : σ → ℤ) (p : Pu w σ R) : sh q w R v (sh q w R (-v') p) = sh q w R (v - v') p := by
  rw [← AlgHom.comp_apply, sh, sh, sh, tau_comp, mul_one, one_mulVec]
  congr 2
  funext e
  simp [sub_eq_add_neg]
theorem sh_zero (p : Pu w σ R) : sh q w R 0 p = p := by
  have : (fun e => ((0 : σ → ℤ) e : WittVector q R)) = 0 := funext fun e => Int.cast_zero
  rw [sh, this, tau_one]; rfl
theorem sh_X (v : σ → ℤ) (x : σ × Fin w) : sh q w R v (X x) = (UU q w R x.1 + (v x.1 : ℤ)).coeff x.2 := by
  rw [sh, tau_X, affineUniversalWitt_one, map_intCast]
theorem sh_X_eq (h : (q : R) = 0) (v : σ → ℤ) (x : σ × Fin w) (hv : (q : ℤ) ^ (x.2 + 1 : ℕ) ∣ v x.1) : sh q w R v (X x) = X x := by
  have h' : (q : Pu w σ R) = 0 := by rw [← map_natCast (C : R →+* Pu w σ R), h, map_zero]
  obtain ⟨c, hc⟩ := hv
  rw [sh_X]
  refine ((sub_mem_verschiebungIdeal_iff (j := x.2 + 1)).1 ?_ _ (Nat.lt_succ_self _)).trans (universalWitt_coeff (q := q) x.1 x.2.2)
  rw [add_sub_cancel_left, hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact Ideal.mul_mem_right _ _ (pow_mem_verschiebungIdeal h' (natCast_mem_verschiebungIdeal_one h') _)
theorem sh_X_unit (h : (q : R) = 0) (v : σ → ℤ) (x : σ × Fin w) (c : ℤ) (hc : ¬(q : ℤ) ∣ c) (hv : v x.1 = c * q ^ (x.2 : ℕ)) :
    IsUnit (Ideal.Quotient.mk (a0 q w σ R) (sh q w R v (X x))) := by
  refine a0_unit _ ?_
  rcases subsingleton_or_charP h with H | H
  · exact isUnit_of_subsingleton _
  have e : WittVector.map (MvPolynomial.constantCoeff : Pu w σ R →+* R) (UU q w R x.1) = 0 := WittVector.ext fun i => by
    rw [map_coeff, UU, coeff_mk]
    split_ifs <;> simp
  have e2 := mul_pow_charP_coeff_succ (p := q) (c : WittVector q R) (m := 0) (n := x.2)
  rw [zero_add, ← WittVector.constantCoeff_apply, map_intCast] at e2
  rw [sh_X, ← map_coeff, map_add, e, zero_add, map_intCast, hv, Int.cast_mul, Int.cast_pow, Int.cast_natCast, e2]
  obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hq.out).irreducible.coprime_iff_not_dvd.2 hc
  refine IsUnit.pow _ (IsUnit.of_mul_eq_one (b : R) ?_)
  have := congrArg (Int.cast : ℤ → R) hab
  push_cast at this
  rwa [h, mul_zero, zero_add, mul_comm] at this

theorem grid_onto (k : ℕ) (t : σ × Fin w → ℕ → ℤ) (h : (q : R) = 0) (ht : ∀ x, ∀ i ≤ k, ∀ j < i, ¬(q : ℤ) ∣ t x i - t x j)
    (y : (σ × Fin w → ℕ) → Pu w σ R) : ∃ p, weightedTotalDegree (wt q w) p ≤ q ^ (w - 1) * k ∧ ∀ d, ∑ x, d x + card σ * w ≤ k →
      tau q w 1 (fun e => (node q w t d e : WittVector q R)) p - y d ∈ a0 q w σ R := by
  have hle : ∀ d : σ × Fin w → ℕ, ∀ x, d x ≤ ∑ x, d x := fun d x =>
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  let ε := (Fintype.equivFin σ).symm
  refine (tri (fun d : σ × Fin w → ℕ => toLex fun z : Fin w ×ₗ Fin (card σ) => d (ε (ofLex z).2, (ofLex z).1))
    (weightedDegreeSubgroup R (wt q w) (q ^ (w - 1) * k))
    (fun d => (Ideal.Quotient.mk (a0 q w σ R)).comp (sh q w R (node q w t d) : Pu w σ R →+* Pu w σ R))
    ((Fintype.piFinset fun _ => Finset.range (k + 1)).filter fun d => ∑ x, d x + card σ * w ≤ k) (fun d hd z => ?_)
    fun d => Ideal.Quotient.mk _ (y d)).elim fun p ⟨hp, H⟩ => ?_
  swap
  · refine ⟨p, mem_weightedDegreeSubgroup.1 hp, fun d hd => Ideal.Quotient.eq.1 (H d (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun x => ?_, hd⟩))⟩
    have := hle d x
    exact Finset.mem_range.2 (by omega)
  have hd := (Finset.mem_filter.1 hd).2
  have hs : ∀ v n (p : Pu w σ R), p ∈ weightedDegreeSubgroup R (wt q w) n → sh q w R v p ∈ weightedDegreeSubgroup R (wt q w) n := fun v n p hp =>
    mem_weightedDegreeSubgroup.2 ((tau_wt _ _ p).trans (mem_weightedDegreeSubgroup.1 hp))
  obtain ⟨A, hA⟩ : ∃ A : Pu w σ R, A = ∏ x, ∏ j ∈ Finset.range (d x),
    sh q w R (-node q w t (Function.update d x j)) (X x) ^ q ^ (w - 1 - x.2) := ⟨_, rfl⟩
  have hJ : ∀ d', Ideal.Quotient.mk (a0 q w σ R) (sh q w R (node q w t d') A) = ∏ x, ∏ j ∈ Finset.range (d x),
      Ideal.Quotient.mk (a0 q w σ R) (sh q w R (node q w t d' - node q w t (Function.update d x j)) (X x)) ^ q ^ (w - 1 - x.2) := fun d' => by
    simp only [hA, map_prod, map_pow, sh_sh]
  have hu : IsUnit (Ideal.Quotient.mk (a0 q w σ R) (sh q w R (node q w t d) A)) := by
    rw [hJ]
    refine IsUnit.prod_iff.2 fun x _ => IsUnit.prod_iff.2 fun j hj => IsUnit.pow _
      (sh_X_unit h _ x (t x (d x) - t x j) (ht x _ (by have := hle d x; omega) j (Finset.mem_range.1 hj)) ?_)
    rw [Pi.sub_apply, node, node, ← Finset.sum_sub_distrib, Finset.sum_eq_single x.2, Function.update_self, sub_mul]
    · intro i _ hi
      rw [Function.update_of_ne fun e => hi (congrArg Prod.snd e), sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  obtain ⟨s, hs'⟩ := Ideal.Quotient.mk_surjective (u * z)
  obtain ⟨r, hr, hr'⟩ := exists_weightedDegree_sub_mem_powerIdeal (q := q) s
  have hw : A ∈ weightedDegreeSubgroup R (wt q w) (∑ x, ∑ _j ∈ Finset.range (d x), q ^ (w - 1)) := by
    rw [hA]
    refine (isFiltration_weightedDegreeSubgroup _).prod _ fun x _ => (isFiltration_weightedDegreeSubgroup _).prod _ fun j _ => ?_
    rw [← wt_mul x]
    exact (isFiltration_weightedDegreeSubgroup _).pow (hs _ _ _ (X_mem_weightedDegreeSubgroup _ x)) _
  refine ⟨A * sh q w R (-node q w t d) r, (isFiltration_weightedDegreeSubgroup _).1 ?_ ((isFiltration_weightedDegreeSubgroup _).2.2 _ _ _ hw _ (hs _ _ _ hr)), ?_, fun d' hne hlt => ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [← Finset.sum_mul, ← add_mul, mul_comm]
    exact Nat.mul_le_mul_left _ hd
  · rw [RingHom.comp_apply, RingHom.coe_coe, map_mul, map_mul, sh_sh, sub_self, sh_zero, ← Ideal.Quotient.eq.2 hr', hs', ← mul_assoc, hu, one_mul]
  · obtain ⟨z, h1, h2⟩ := lt_of_le_of_ne hlt fun e => hne (funext fun x => by
      simpa using congrFun (toLex.injective e) (toLex (x.2, ε.symm x.1)))
    obtain ⟨x, hx⟩ : ∃ x, x = (ε (ofLex z).2, (ofLex z).1) := ⟨_, rfl⟩
    have h2 : d' x < d x := hx ▸ h2
    have h1 : ∀ i < x.2, d' (x.1, i) = d (x.1, i) := fun i hi => by
      subst hx
      exact h1 (toLex (i, (ofLex z).2)) (Prod.Lex.left _ _ hi)
    rw [RingHom.comp_apply, RingHom.coe_coe, map_mul, map_mul, hJ, Finset.prod_eq_zero (Finset.mem_univ x), zero_mul]
    refine Finset.prod_eq_zero (Finset.mem_range.2 h2) ?_
    rw [sh_X_eq h, ← map_pow]
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (X_pow_mem_powerIdeal x)
    rw [Pi.sub_apply, node, node, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rcases lt_trichotomy i x.2 with c | rfl | c
    · rw [Function.update_of_ne fun e => c.ne (congrArg Prod.snd e), h1 i c, sub_self]
      exact dvd_zero _
    · rw [Function.update_self, sub_self]
      exact dvd_zero _
    · rw [← sub_mul]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ c) _
end MumfordTateTateForms.AW
