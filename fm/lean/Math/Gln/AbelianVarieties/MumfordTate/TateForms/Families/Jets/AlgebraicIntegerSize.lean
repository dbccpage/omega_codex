import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem conjugateBound_finset_prod {J : Type} (s : Finset J) {H : J → ℝ} {x : J → ℂ} (h : ∀ j ∈ s, IsSmallAlgebraicInteger (H j) (x j)) :
    IsSmallAlgebraicInteger (∏ j ∈ s, H j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨isIntegral_one, fun σ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem conjugateBound_one_coeff_monomial (β e : Fin n →₀ ℕ) : IsSmallAlgebraicInteger 1 (MvPowerSeries.coeff β (MvPowerSeries.monomial e (1 : ℂ))) := by
  rw [MvPowerSeries.coeff_monomial]
  split_ifs
  · exact ⟨isIntegral_one, fun σ => by simp⟩
  · exact ⟨isIntegral_zero, fun σ => by simp⟩

theorem exists_prod_X_pow_eq_monomial (p : Fin n → ℕ) :
    ∃ e, (∏ i, (MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) ^ p i) = MvPowerSeries.monomial e 1 := by
  classical
  refine Finset.prod_induction _ (fun M => ∃ e, M = MvPowerSeries.monomial e (1 : ℂ)) ?_ ?_ ?_
  · rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', by rw [MvPowerSeries.monomial_mul_monomial, mul_one]⟩
  · exact ⟨0, by ext m; simp [MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one]⟩
  · intro i _
    exact ⟨_, MvPowerSeries.X_pow_eq i (p i)⟩

theorem C_add_X_pow_eq_sum_choose (c : ℂ) (i : Fin n) (a : ℕ) :
    (MvPowerSeries.C c + MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) ^ a =
      ∑ j ∈ Finset.range (a + 1), MvPowerSeries.C (c ^ (a - j) * (a.choose j : ℂ)) * MvPowerSeries.X i ^ j := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, map_natCast]
  ring

theorem nice_gr (h : Std Φ K l) (z : Φ.T) : ∃ C : ℕ, ∀ N (X : Tow Φ K N) t s W (f : X.S) (σ : X.G), X.Nice t s f →
    JGr (Real.exp (C * (s + t * Nat.log 2 (W + 2)))) W (Φ.ser z (ext Φ (σ.1 f).1)) := by
  obtain ⟨A, hA1, hA2⟩ : ∃ A : ℝ, 1 ≤ A ∧
      (2 + ‖fun i => yy Φ i z‖) ^ (cc Φ ^ 2 + 1) / ‖bd Φ z‖ ≤ A := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hBz : 0 < ‖bd Φ z‖ := norm_pos_iff.2 (bd_ne h.fam z)
  have hAe : A ≤ Real.exp ⌈Real.log A⌉₊ := by
    calc A = Real.exp (Real.log A) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (Nat.le_ceil _)
  refine ⟨⌈Real.log A⌉₊, fun N X t s W f σ hf β hβ => ?_⟩
  obtain ⟨hh, hh1, -, hhb⟩ := hf β
  have hbR : (bd Φ)⁻¹ ∈ RegK Φ K :=
    Subring.subset_closure (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  let binv : X.S := ⟨(bd Φ)⁻¹, X.le hbR⟩
  let ψ : X.S →+* ℂ := ((Pi.evalRingHom (fun _ : Φ.T => ℂ) z).comp X.S.subtype).comp σ.1.toRingHom
  have hfix : ∀ q : X.S, q.1 ∈ RegK Φ K → σ.1 q = q := fun q hq => (X.fixed q).2 hq σ.1 σ.2
  have hD : X.D β f = binv ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) * hh := by
    apply Subtype.ext
    funext τ
    have e1 := congrFun hh1 τ
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Pi.mul_apply, Pi.pow_apply] at e1 ⊢
    rw [e1, ← mul_assoc, ← mul_pow]
    simp only [binv, Pi.inv_apply]
    rw [inv_mul_cancel₀ (bd_ne h.fam τ), one_pow, one_mul]
  have hb : ψ binv = (bd Φ z)⁻¹ := by
    show (σ.1 binv).1 z = _
    rw [hfix binv hbR]
    rfl
  have hy : (fun i => ψ (X.y i)) = fun i => yy Φ i z := by
    funext i
    show (σ.1 (X.y i)).1 z = _
    rw [hfix (X.y i) (pol_le (Subring.subset_closure (Or.inr ⟨i, rfl⟩)))]
    rfl
  have hbound : ‖ψ hh‖ ≤ (2 + ‖fun i => yy Φ i z‖) ^ ((cc Φ ^ 2 + 1) * (s + t * β.degree * Nat.log 2 (β.degree + 2))) := by
    have := hhb ψ
    rwa [hy] at this
  have hcoef : MvPowerSeries.coeff β (Φ.ser z (ext Φ (σ.1 f).1)) = ψ (X.D β f) / ((∏ i, (β i).factorial : ℕ) : ℂ) := by
    have h1 : ψ (X.D β f) = dy Φ β (σ.1 f).1 z := congrFun (X.comm σ β f) z
    rw [h1]
    unfold dy
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]
  have hfac : (1 : ℝ) ≤ ‖((∏ i, (β i).factorial : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
  have hL : Nat.log 2 (β.degree + 2) ≤ Nat.log 2 (W + 2) := Nat.log_mono_right (by omega)
  have hs' : s + t * β.degree * Nat.log 2 (β.degree + 2) ≤ (s + t * Nat.log 2 (W + 2)) * (β.degree + 1) := by
    have h2 : t * β.degree * Nat.log 2 (β.degree + 2) ≤ t * β.degree * Nat.log 2 (W + 2) := Nat.mul_le_mul_left _ hL
    have h3 : (s + t * Nat.log 2 (W + 2)) * (β.degree + 1) =
        s + t * β.degree * Nat.log 2 (W + 2) + (s * β.degree + t * Nat.log 2 (W + 2)) := by ring
    rw [h3]
    exact le_trans (Nat.add_le_add_left h2 s) (Nat.le_add_right _ _)
  rw [hcoef, hD, map_mul, map_pow, hb, norm_div, norm_mul, norm_pow, norm_inv]
  calc _ ≤ ‖bd Φ z‖⁻¹ ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) * ‖ψ hh‖ := div_le_self (by positivity) hfac
    _ ≤ ‖bd Φ z‖⁻¹ ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) *
        (2 + ‖fun i => yy Φ i z‖) ^ ((cc Φ ^ 2 + 1) * (s + t * β.degree * Nat.log 2 (β.degree + 2))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((2 + ‖fun i => yy Φ i z‖) ^ (cc Φ ^ 2 + 1) / ‖bd Φ z‖) ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) := by
        rw [div_eq_mul_inv, mul_pow, ← pow_mul, mul_comm]
    _ ≤ A ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) := pow_le_pow_left₀ (by positivity) hA2 _
    _ ≤ Real.exp ⌈Real.log A⌉₊ ^ (s + t * β.degree * Nat.log 2 (β.degree + 2)) := pow_le_pow_left₀ (by linarith) hAe _
    _ ≤ Real.exp ⌈Real.log A⌉₊ ^ ((s + t * Nat.log 2 (W + 2)) * (β.degree + 1)) :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hs'
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

theorem pow_ht [FiniteDimensional ℚ K] (y : Fin n → ℂ) (hy : ∀ i, y i ∈ K) : ∃ C : ℕ, ∀ W : ℕ, ∃ D : ℕ, D ≠ 0 ∧ ∀ (a : Fin n → ℕ) β, (∀ i, a i ≤ W) →
    IsSmallAlgebraicInteger (Real.exp (C * W)) (D * MvPowerSeries.coeff β (∏ i, (.C (y i) + .X i : MvPowerSeries (Fin n) ℂ) ^ a i)) := by
  classical
  have halg : ∀ i, IsAlgebraic ℚ (y i) := fun i => by
    have : IsAlgebraic ℚ (⟨y i, hy i⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
    exact IntermediateField.isAlgebraic_iff.1 this
  obtain ⟨d, Hb, hd, hHb, hs⟩ := exists_common_denominator_small_family halg
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * Hb * d := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith
  have hMe : M ≤ Real.exp ⌈Real.log M⌉₊ := by
    calc M = Real.exp (Real.log M) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 (Nat.le_ceil _)
  refine ⟨n * ⌈Real.log M⌉₊, fun W => ⟨d ^ (n * W), pow_ne_zero _ hd, fun a β ha => ?_⟩⟩
  rw [Finset.prod_congr rfl (fun i _ => C_add_X_pow_eq_sum_choose (y i) i (a i)), Finset.prod_univ_sum, map_sum, Finset.mul_sum]
  have hDp : ((d ^ (n * W) : ℕ) : ℂ) = ∏ _i : Fin n, (d : ℂ) ^ W := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    push_cast
    rfl
  refine (IsSmallAlgebraicInteger.sum _ (H := fun _ => (∏ _i : Fin n, (2 * Hb * d : ℝ) ^ W) * 1) fun p hp => ?_).mono ?_
  · rw [Finset.prod_mul_distrib, ← map_prod MvPowerSeries.C, MvPowerSeries.coeff_C_mul]
    obtain ⟨e, he⟩ := exists_prod_X_pow_eq_monomial p
    rw [he, ← mul_assoc]
    refine IsSmallAlgebraicInteger.mul ?_ (conjugateBound_one_coeff_monomial β e)
    rw [hDp, ← Finset.prod_mul_distrib]
    refine conjugateBound_finset_prod _ fun i _ => ?_
    have hpi : p i ≤ a i := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hp i))
    have heW : a i - p i ≤ W := le_trans (Nat.sub_le _ _) (ha i)
    have hsplit : (d : ℂ) ^ W = (d : ℂ) ^ (a i - p i) * (d : ℂ) ^ (W - (a i - p i)) := by
      rw [← pow_add, Nat.add_sub_cancel' heW]
    have key := ((isSmallAlgebraicInteger_natCast ((a i).choose (p i))).mul ((hs i).pow (a i - p i))).mul ((isSmallAlgebraicInteger_natCast d).pow (W - (a i - p i)))
    have e2 : (d : ℂ) ^ W * (y i ^ (a i - p i) * ((a i).choose (p i) : ℂ)) =
        ((a i).choose (p i) : ℂ) * ((d : ℂ) * y i) ^ (a i - p i) * (d : ℂ) ^ (W - (a i - p i)) := by
      rw [hsplit]
      ring
    rw [e2]
    refine key.mono ?_
    have h1 : (((a i).choose (p i) : ℕ) : ℝ) ≤ 2 ^ W := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (ha i))
    have h2 : Hb ^ (a i - p i) ≤ Hb ^ W := pow_le_pow_right₀ hHb heW
    have h3 : (d : ℝ) ^ (W - (a i - p i)) ≤ (d : ℝ) ^ W := pow_le_pow_right₀ hd1 (Nat.sub_le _ _)
    calc _ ≤ 2 ^ W * Hb ^ W * (d : ℝ) ^ W := by gcongr
      _ = (2 * Hb * d) ^ W := by rw [mul_pow, mul_pow]
  · rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcard : (Fintype.piFinset fun i => Finset.range (a i + 1)).card ≤ (2 ^ W) ^ n := by
      rw [Fintype.card_piFinset]
      calc ∏ i, (Finset.range (a i + 1)).card ≤ ∏ _i : Fin n, 2 ^ W := by
            refine Finset.prod_le_prod' fun i _ => ?_
            rw [Finset.card_range]
            exact le_trans (Nat.succ_le_succ (ha i)) (Nat.lt_two_pow_self (n := W))
        _ = (2 ^ W) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ((Fintype.piFinset fun i => Finset.range (a i + 1)).card : ℝ) * ((2 * Hb * d) ^ W) ^ n
        ≤ ((2 : ℝ) ^ W) ^ n * ((2 * Hb * d) ^ W) ^ n := by
          gcongr
          exact_mod_cast hcard
      _ = M ^ (W * n) := by
          rw [← mul_pow, ← mul_pow, ← pow_mul, hM]
          congr 1
          ring
      _ ≤ Real.exp ⌈Real.log M⌉₊ ^ (W * n) := pow_le_pow_left₀ (by linarith) hMe _
      _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring

theorem exists_ringOfIntegers_and_conjugates_le [NumberField K] {H : ℝ} {x : K} (hx : IsSmallAlgebraicInteger H (x : ℂ)) : ∃ u : NumberField.RingOfIntegers K, (u : K) = x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ H := by
  have hint : IsIntegral ℤ x :=
    (isIntegral_algHom_iff ((K.val : K →+* ℂ).toIntAlgHom) (fun a b hab => Subtype.ext hab)).1 hx.1
  refine ⟨⟨x, hint⟩, rfl, fun σ => ?_⟩
  let ι : IntegersAwayFrom₂ K 1 →+* K :=
    { toFun := fun w => ⟨w.1, (mem_localizedIntegers_one_iff (K := K)).1 w.2 |>.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extends_integers_hom (K := K) (σ.comp ι)
  have e1 := hτ ⟨(x : ℂ), (mem_localizedIntegers_one_iff (K := K)).2 ⟨x.2, hx.1⟩⟩
  have e2 : (σ.comp ι) ⟨(x : ℂ), (mem_localizedIntegers_one_iff (K := K)).2 ⟨x.2, hx.1⟩⟩ = σ x := rfl
  rw [← e2, e1]
  exact hx.2 τ
end MumfordTateTateForms.LU
