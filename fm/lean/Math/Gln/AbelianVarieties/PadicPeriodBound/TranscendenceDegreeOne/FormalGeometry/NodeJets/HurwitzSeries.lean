import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {n M N s : ℕ}

theorem series_vanishing_holds : NodeJetVanishing := fun n L S _ F => by
  refine ⟨⟨fun h => ?_, fun h β hβ => ?_⟩, fun y => ?_⟩
  · let G : Fin n → PS n S := fun i β => if h : ∃ i, L ≤ β i then (if h.choose = i then coeff β F else 0) else 0
    have e : F = ∑ i, G i := MvPowerSeries.ext fun β => by
      rw [map_sum]
      show _ = ∑ i, G i β
      by_cases a : ∃ i, L ≤ β i
      · simp [G, a]
      · simp only [G, dif_neg a, Finset.sum_const_zero]
        exact h β fun i => not_le.1 fun b => a ⟨i, b⟩
    rw [e]
    refine Ideal.sum_mem _ fun i _ => Ideal.mem_of_dvd _ (MvPowerSeries.X_pow_dvd_iff.2 fun β b => ?_) (Ideal.subset_span ⟨i, rfl⟩)
    show G i β = 0
    simp only [G]
    split_ifs with a a'
    · exact absurd (a' ▸ a.choose_spec) (not_le.2 b)
    all_goals rfl
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => MvPowerSeries.X_pow_dvd_iff.1 (dvd_mul_left _ _) β (hβ i)
  · let B : Finset (Fin n →₀ ℕ) := (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => L)).filter fun β => ∀ i, β i < L
    let Q : MvPolynomial (Fin n) S := ∑ β ∈ B, .monomial β (coeff β F)
    let t : MvPolynomial (Fin n) S →ₐ[S] MvPolynomial (Fin n) S := MvPolynomial.aeval fun i => .X i - .C (y i)
    have e : (pat y).comp t = MvPolynomial.coeToMvPowerSeries.algHom S := MvPolynomial.algHom_ext fun i => by
      simp [pat, t, MvPowerSeries.algebraMap_apply]
    have c : ∀ β, coeff β (pat y (t Q)) = if ∀ i, β i < L then coeff β F else 0 := fun β => by
      have : β ∈ B ↔ ∀ i, β i < L := by
        simp only [B, Finset.mem_filter, Finset.mem_Iic]
        exact and_iff_right_of_imp fun a i => (a i).le
      rw [show pat y (t Q) = _ from DFunLike.congr_fun e Q]
      simp [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, this]
    refine ⟨t Q, fun i => ?_, fun β b => by rw [map_sub, c, if_pos b, sub_self], c⟩
    rw [map_sum]
    refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun β b => ?_)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.degreeOf_C_mul_le ..).trans ((MvPolynomial.degreeOf_prod_le ..).trans ?_)
    refine (Finset.sum_le_sum (g := fun j => if i = j then β j else 0) fun j _ => ?_).trans (by simpa using ((Finset.mem_filter.1 b).2 i).le)
    refine (MvPolynomial.degreeOf_pow_le ..).trans ?_
    have : MvPolynomial.degreeOf i (.X j - .C (y j) : MvPolynomial (Fin n) S) ≤ if i = j then 1 else 0 := by
      rcases subsingleton_or_nontrivial S with _ | _
      · rw [Subsingleton.elim (_ - _) 0]; simp
      exact (MvPolynomial.degreeOf_sub_le ..).trans (by simp [MvPolynomial.degreeOf_X])
    split_ifs at this ⊢ with a
    · simpa using Nat.mul_le_mul_left _ this
    · simpa using .inr (Nat.le_zero.1 this)

theorem h_int (m : ℕ) : IsIntegral ℤ (m : ℂ) := isIntegral_int_natCast_complex m
theorem h_deg (β : Fin n →₀ ℕ) : β.degree = ∑ i, β i := Finsupp.degree_eq_sum β
theorem h_bin (β : Fin n →₀ ℕ) (a b : ℝ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β, (∏ i, (β i).choose (x.1 i) : ℕ) * (a ^ x.1.degree * b ^ x.2.degree) = (a + b) ^ β.degree := by
  rw [h_deg, ← Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun i _ => (Commute.all a b).add_pow' (β i), Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun x i => (x.1 i, x.2 i)) (fun f => (Finsupp.equivFunOnFinite.symm fun i => (f i).1, Finsupp.equivFunOnFinite.symm fun i => (f i).2))
    (fun x h => ?_) (fun f h => ?_) (fun x _ => by simp) (fun f _ => by simp) fun x _ => ?_
  · simp only [Fintype.mem_piFinset, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact fun i => DFunLike.congr_fun h i
  · simp only [Fintype.mem_piFinset, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact Finsupp.ext h
  · simp [h_deg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
theorem h_fac {β : Fin n →₀ ℕ} {x} (h : x ∈ Finset.HasAntidiagonal.antidiagonal β) : fac β = (∏ i, (β i).choose (x.1 i)) * (fac x.1 * fac x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h]
  simp only [fac, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Finsupp.add_apply, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add, mul_assoc]
theorem Hur.mul {s'} {F F' : PS n ℂ} (h : Hur M N s F) (h' : Hur M N s' F') : Hur M N (s + s') (F * F') := fun β b => by
  have d : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal β, β.degree = x.1.degree + x.2.degree := fun x a => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 a, map_add]
  rw [MvPowerSeries.coeff_mul, Finset.mul_sum, Finset.mul_sum]
  refine ⟨IsIntegral.sum _ fun x a => ?_, fun σ => ?_⟩
  · have := d x a
    convert (h_int (∏ i, (β i).choose (x.1 i))).mul ((h x.1 (by omega)).1.mul (h' x.2 (by omega)).1) using 1
    rw [h_fac a, this]; simp only [Nat.cast_mul, Nat.cast_pow]; ring
  · rw [map_sum, Nat.cast_add, add_mul, ← h_bin, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x a => ?_)
    have := d x a
    have q := mul_le_mul ((h x.1 (by omega)).2 σ) ((h' x.2 (by omega)).2 σ) (norm_nonneg _) (by positivity)
    rw [h_fac a, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_mul_mul_comm, map_mul, map_mul σ (_ * _), map_natCast, norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (q.trans_eq (by ring)) (Nat.cast_nonneg _)
theorem h_dvd {a b : ℕ} {x : ℂ} (h : IsIntegral ℤ (a * x)) (d : a ∣ b) : IsIntegral ℤ (b * x) := by
  obtain ⟨c, rfl⟩ := d
  convert (h_int c).mul h using 1
  push_cast; ring
theorem Hur.mono {s' N'} {F : PS n ℂ} (h : Hur M N s F) (a : s ≤ s') (d : N ∣ N') (z : N' ≠ 0) : Hur M N' s' F := fun β b => by
  have l : (N : ℝ) ≤ N' := Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero z) d)
  have o : (1 : ℝ) ≤ N' := Nat.one_le_cast.2 (Nat.pos_of_ne_zero z)
  refine ⟨h_dvd (h β b).1 (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd_of_le d (by omega)) _), fun σ => ((h β b).2 σ).trans ?_⟩
  have : (N : ℝ) ^ s ≤ N' ^ s' := (pow_le_pow_left₀ (by positivity) l _).trans (pow_le_pow_right₀ o a)
  gcongr
theorem Hur.sum {J : Type} {A : Finset J} {a : J → ℤ} {F : J → PS n ℂ} {t} (h : ∀ i ∈ A, Hur M N s (F i)) (l : ∑ i ∈ A, |a i| ≤ N ^ t) :
    Hur M N (s + t) (∑ i ∈ A, a i • F i) := fun β b => by
  simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm]
  refine ⟨IsIntegral.sum _ fun i m => (h_dvd (h i m β b).1 (Nat.mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _)).zsmul _, fun σ => ?_⟩
  have l' : ∑ i ∈ A, |(a i : ℝ)| ≤ N ^ t := by exact_mod_cast l
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => |(a i : ℝ)| * ((s * N) ^ β.degree * N ^ s)) fun i m => ?_).trans ?_)
  · rw [zsmul_eq_mul, norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left ((h i m β b).2 σ) (abs_nonneg _)
  · rw [← Finset.sum_mul, mul_comm, pow_add, mul_assoc]
    gcongr
    omega
theorem hurwitz_one : Hur (n := n) M N 0 1 := fun β _ => by
  rw [MvPowerSeries.coeff_one]
  split_ifs with a
  · subst a; simp [fac, isIntegral_one]
  · simp [isIntegral_zero]
theorem hurwitz_C {x : ℂ} (a : IsIntegral ℤ (N * x)) (b : ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ N) : Hur (n := n) M N 1 (.C x) := fun β _ => by
  rw [MvPowerSeries.coeff_C]
  split_ifs with c
  · subst c; simpa [fac] using ⟨a, b⟩
  · simp [isIntegral_zero]; positivity
theorem hurwitz_series_holds : NodeJetsHurwitzStatement := fun n M N z => by
  have o : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.pos_of_ne_zero z)
  refine ⟨hurwitz_one, fun i β _ => ?_, fun _ => hurwitz_C, fun _ _ _ _ => Hur.mul, fun _ _ _ _ => Hur.mono, fun _ _ _ _ _ _ => Hur.sum, fun K _ s F β h b => ?_⟩
  · rw [MvPowerSeries.coeff_X]
    split_ifs with c
    · subst c
      rw [fac, prod_factorial_single_one, mul_one, mul_one]
      exact ⟨h_int _, fun σ => by simpa using one_le_mul_of_one_le_of_one_le o o⟩
    · simp [isIntegral_zero]; positivity
  · have d : fac β ∣ M.factorial := (Nat.prod_factorial_dvd_factorial_sum _ _).trans (Nat.factorial_dvd_factorial (h_deg β ▸ b))
    have i := h_dvd (h β b).1 (Nat.mul_dvd_mul (pow_dvd_pow N (Nat.add_le_add_right b s)) d)
    refine ⟨⟨(N ^ (M + s) * M.factorial : ℕ) * coeff β F, (isIntegral_algebraMap_iff (A := K) (B := ℂ)).1 (by rw [map_mul, map_natCast]; exact i)⟩, rfl, fun σ => ?_⟩
    haveI : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨τ, e⟩ := MumfordTateTateForms.ext_hom (algebraMap K ℂ) σ
    have q := (h β b).2 τ
    rw [MvPowerSeries.coeff_map, map_mul, e, map_natCast, norm_mul, Complex.norm_natCast] at q
    have f1 : (1 : ℝ) ≤ fac β := Nat.one_le_cast.2 (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    replace q := (le_mul_of_one_le_left (norm_nonneg _) f1).trans q
    show ‖σ (_ * _)‖ ≤ _
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, two_mul, pow_add _ (M + s)]
    have s1 : (1 : ℝ) ≤ s + 1 := by simp
    have m1 : (1 : ℝ) ≤ M + 1 := by simp
    refine mul_le_mul ?_ (q.trans ?_) (norm_nonneg _) (by positivity)
    · have : (M.factorial : ℝ) ≤ ((s + 1) * (M + 1)) ^ (M + s) := by
        exact_mod_cast M.factorial_le_pow.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
      rw [mul_pow, mul_comm _ (_ ^ _ : ℝ)]; push_cast; gcongr
    · have a : (s + 1 : ℝ) * N ≤ (s + 1) * (M + 1) * N := by gcongr; exact le_mul_of_one_le_right (by positivity) m1
      rw [pow_add]
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) a) _).trans (pow_le_pow_right₀ ((one_le_mul_of_one_le_of_one_le s1 o).trans a) b))
        (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_left (by positivity) s1).trans a) _) (by positivity) (by positivity)

end TranscendenceDegreeOne.E
