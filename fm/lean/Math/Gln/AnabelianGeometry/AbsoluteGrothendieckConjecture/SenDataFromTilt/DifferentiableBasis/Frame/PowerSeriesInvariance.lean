import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Frame.Bounds

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem nullColMatrix_val_natCast {J : Type} (n : ℕ) :
    ((n : nullColMatrix ℂ_[p] J)).1 = fun i j => (n : ℂ_[p]) * infiniteIdentityMatrix i j := by
  induction n with
  | zero => funext i j; simp
  | succ n ih =>
    funext i j
    rw [Nat.cast_succ, nullColMatrix_val_add, nullColMatrix_val_one, Pi.add_apply, Pi.add_apply, ih]
    push_cast; ring

theorem norm_natCast_nullColMatrix_le {J : Type} (n : ℕ) : ‖((n : nullColMatrix ℂ_[p] J))‖ ≤ ‖(n : ℂ_[p])‖ := by
  classical
  refine nullColMatrix_norm_le_of_forall_le _ _ (norm_nonneg _) (fun i j => ?_)
  rw [nullColMatrix_val_natCast, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  unfold infiniteIdentityMatrix; split_ifs <;> simp

theorem norm_prime_choose_le_inv (m : ℕ) (h1 : 1 ≤ m) (h2 : m < p) :
    ‖((p.choose m : ℕ) : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) h2
  rw [hc, Nat.cast_mul, norm_mul, padicComplex_norm_prime₄]
  exact mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)

theorem nullColMatrix_norm_pow_prime_sub_one_le {J : Type} [Nonempty J] (Y : nullColMatrix ℂ_[p] J)
    (hY : ‖Y - 1‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ))) : ‖Y ^ p - 1‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set Z := Y - 1 with hZ
  have hZ1 : ‖Z‖ ≤ 1 := hY.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by norm_num))
  have hYZ : Y = Z + 1 := by rw [hZ]; abel
  rw [hYZ, (Commute.one_right Z).add_pow, Finset.sum_range_succ', pow_zero, one_pow, one_mul,
    Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun m hm => ?_)
  rw [Finset.mem_range] at hm
  rw [one_pow, mul_one]
  refine (norm_mul_le _ _).trans ?_
  have hpow : ‖Z ^ (m + 1)‖ ≤ ‖Z‖ ^ (m + 1) := norm_pow_le' Z (Nat.succ_pos m)
  rcases Nat.lt_or_ge (m + 1) p with hlt | hge
  · have hc := (norm_natCast_nullColMatrix_le (J := J) (p.choose (m + 1))).trans
      (norm_prime_choose_le_inv (m + 1) (by omega) hlt)
    have hZm : ‖Z ^ (m + 1)‖ ≤ 1 := hpow.trans (pow_le_one₀ (norm_nonneg _) hZ1)
    calc ‖Z ^ (m + 1)‖ * ‖((p.choose (m + 1) : ℕ) : nullColMatrix ℂ_[p] J)‖ ≤ 1 * (p : ℝ)⁻¹ := by
          gcongr
      _ = (p : ℝ)⁻¹ := one_mul _
  · have hm' : m + 1 = p := by omega
    rw [hm', Nat.choose_self, Nat.cast_one, norm_one, mul_one]
    rw [hm'] at hpow
    refine hpow.trans ?_
    calc ‖Z‖ ^ p ≤ ‖Z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hZ1 hp2
      _ ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = (p : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num; exact Real.rpow_neg_one _

theorem norm_nullColScalarMatrix_le {J : Type} (c : ℂ_[p]) : ‖(nullColScalarMatrix c : nullColMatrix ℂ_[p] J)‖ ≤ ‖c‖ := by
  classical
  refine nullColMatrix_norm_le_of_forall_le _ _ (norm_nonneg _) (fun i j => ?_)
  show ‖c * infiniteIdentityMatrix i j‖ ≤ ‖c‖
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  unfold infiniteIdentityMatrix; split_ifs <;> simp

theorem norm_ringChoose_padicComplex_le_one (a : ℤ_[p]) (k : ℕ) :
    ‖((((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]))‖ ≤ 1 := by
  have : ((((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p])) =
      algebraMap ℚ_[p] ℂ_[p] (((Ring.choose a k : ℤ_[p]) : ℚ_[p])) := rfl
  rw [this, padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]
  exact PadicInt.norm_le_one _

theorem summable_matrix_binomial_series {J : Type} [Nonempty J] (Y : nullColMatrix ℂ_[p] J) (hY : ‖Y - 1‖ < 1)
    (a : ℤ_[p]) :
    Summable (fun k : ℕ => nullColScalarMatrix (((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) *
      (Y - 1) ^ k) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hY)
  refine (norm_mul_le _ _).trans ?_
  calc ‖(nullColScalarMatrix (((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) : nullColMatrix ℂ_[p] J)‖ *
        ‖(Y - 1) ^ k‖ ≤ 1 * ‖Y - 1‖ ^ k := by
        gcongr
        · exact (norm_nullColScalarMatrix_le _).trans (norm_ringChoose_padicComplex_le_one a k)
        · exact norm_pow_le _ k
    _ = ‖Y - 1‖ ^ k := one_mul _

theorem czeroMatrixGaloisHom_matrixPadicPow_of_fixed {J : Type} [Nonempty J] (Y : nullColMatrix ℂ_[p] J) (hY : ‖Y - 1‖ < 1)
    (σ : baseGaloisGroup p) (hσ : czeroMatrixGaloisHom σ Y = Y) (a : ℤ_[p]) :
    czeroMatrixGaloisHom σ (matrixPadicPow p Y a) = matrixPadicPow p Y a := by
  have hc : Continuous (czeroMatrixGaloisHom (I := J) σ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by rw [one_mul, czeroMatrixGaloisHom_norm])
  unfold matrixPadicPow
  rw [((summable_matrix_binomial_series Y hY a).hasSum.map (czeroMatrixGaloisHom σ) hc).tsum_eq.symm]
  refine tsum_congr (fun k => ?_)
  simp only [Function.comp_apply, map_mul, map_pow, map_sub, map_one, hσ]
  congr 1
  apply Subtype.ext; funext i j
  rw [czeroMatrixGaloisHom_val]
  show σ • ((((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * infiniteIdentityMatrix i j) =
    (((Ring.choose a k : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) * infiniteIdentityMatrix i j
  rw [baseGaloisGroup_smul_mul, baseGaloisGroup_smul_padic_coe]
  congr 1
  classical
  unfold infiniteIdentityMatrix; split_ifs
  · exact smul_one σ
  · exact smul_zero σ

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
