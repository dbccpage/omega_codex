import Gln.ArtinConjecture.GaloisFields.TraceFormula.SpectralMeasure.Statement
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGaloisProofs.SliceSpectralMeasureAssembly

theorem dyadic_term_le_geometric {A Lv a0 O M : ℝ} (j : ℕ) (hA : 0 ≤ A) (hLv : 1 ≤ Lv) (ha0 : 0 < a0) (hO : 0 ≤ O)
    (hM : 2 * O + 1 ≤ M) :
    A * (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O * (A * (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O * (2 ^ j * a0) ^ (-M)) ≤
      A ^ 2 * Lv ^ (2 * O) * max 1 a0 ^ (2 * O) * a0⁻¹ ^ M * 2 ^ (2 * O) * (1 / 2) ^ j := by
  set u : ℝ := 2 ^ j with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by linarith
  have hc1 : 1 ≤ max 1 a0 := le_max_left _ _
  have hx : max 1 (2 ^ (j + 1) * a0) ≤ Lv⁻¹ * (Lv * (2 * u * max 1 a0)) := by
    rw [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
    apply max_le
    · nlinarith
    · rw [pow_succ, ← hu]; nlinarith [le_max_right 1 a0]
  have hx' : Lv * max 1 (2 ^ (j + 1) * a0) ≤ Lv * (2 * u * max 1 a0) := by
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ Lv)
    rwa [← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul] at this
  have hP0 : 0 ≤ (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O := by positivity
  have hxO : (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O ≤ Lv ^ O * (2 * u) ^ O * max 1 a0 ^ O := by
    calc (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O ≤ (Lv * (2 * u * max 1 a0)) ^ O :=
          Real.rpow_le_rpow (by positivity) hx' hO
      _ = Lv ^ O * (2 * u) ^ O * max 1 a0 ^ O := by
          rw [show Lv * (2 * u * max 1 a0) = Lv * (2 * u) * max 1 a0 by ring,
            Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  have hQ : (u * a0) ^ (-M) = u ^ (-M) * a0⁻¹ ^ M := by
    rw [Real.mul_rpow hu0.le ha0.le, Real.inv_rpow ha0.le, Real.rpow_neg ha0.le]
  have hsq : ∀ z : ℝ, 0 ≤ z → (z ^ O) ^ 2 = z ^ (2 * O) := fun z hz => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; push_cast; ring_nf
  have h2u : (2 * u) ^ (2 * O) = 2 ^ (2 * O) * u ^ (2 * O) := Real.mul_rpow (by norm_num) hu0.le
  have hgeo : u ^ (2 * O) * u ^ (-M) ≤ (1 / 2) ^ j := by
    rw [← Real.rpow_add hu0]
    calc u ^ (2 * O + -M) ≤ u ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      _ = (1 / 2) ^ j := by rw [Real.rpow_neg_one, hu, one_div, inv_pow]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  calc A * (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O * (A * (Lv * max 1 (2 ^ (j + 1) * a0)) ^ O * (2 ^ j * a0) ^ (-M))
      = A ^ 2 * ((Lv * max 1 (2 ^ (j + 1) * a0)) ^ O) ^ 2 * (u * a0) ^ (-M) := by rw [hu]; ring
    _ ≤ A ^ 2 * (Lv ^ O * (2 * u) ^ O * max 1 a0 ^ O) ^ 2 * (u * a0) ^ (-M) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hA2
        exact pow_le_pow_left₀ hP0 hxO 2
    _ = A ^ 2 * Lv ^ (2 * O) * max 1 a0 ^ (2 * O) * a0⁻¹ ^ M * 2 ^ (2 * O) * (u ^ (2 * O) * u ^ (-M)) := by
        rw [mul_pow, mul_pow, hsq Lv (by linarith), hsq (2 * u) (by positivity), hsq (max 1 a0) (by linarith), h2u, hQ]
        ring
    _ ≤ A ^ 2 * Lv ^ (2 * O) * max 1 a0 ^ (2 * O) * a0⁻¹ ^ M * 2 ^ (2 * O) * (1 / 2) ^ j := by
        apply mul_le_mul_of_nonneg_left hgeo
        positivity

theorem dyadicSliceSum : DyadicSumOverSlices := by
  intro ι P Q a A Lv y O M hy hLv hO hA hM hsupp hbd hcnt
  set a0 : ℝ := y⁻¹ with hyp359
  have ha0 : 0 < a0 := inv_pos.mpr hy
  set S : ℕ → Set ι := fun j => {i | P i ∧ 2 ^ j * a0 ≤ Q i ∧ Q i < 2 ^ (j + 1) * a0} with hSdef
  have hcover : ∀ i, a i ≠ 0 → ∃ j, i ∈ S j := by
    intro i hi
    have hP := hsupp i hi
    have hQ := (hbd i hP).1
    have h1 : 1 ≤ Q i / a0 := by rw [le_div_iff₀ ha0, one_mul]; exact hQ
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, hP, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right hj1 ha0.le
      rwa [div_mul_cancel₀ _ ha0.ne'] at this
    · have := mul_lt_mul_of_pos_right hj2 ha0
      rwa [div_mul_cancel₀ _ ha0.ne'] at this
  have h1 : ∑' i, a i ≤ ∑' j, ∑' i, (S j).indicator a i := by
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases hi : a i = 0
    · rw [hi]; exact zero_le
    · obtain ⟨j, hj⟩ := hcover i hi
      calc a i = (S j).indicator a i := (Set.indicator_of_mem hj a).symm
        _ ≤ ∑' j', (S j').indicator a i := ENNReal.le_tsum (f := fun j' => (S j').indicator a i) j
  set K : ℝ := A ^ 2 * Lv ^ (2 * O) * max 1 a0 ^ (2 * O) * a0⁻¹ ^ M * 2 ^ (2 * O) with hK
  have hK0 : 0 ≤ K := by positivity
  have h2 : ∀ j : ℕ, ∑' i, (S j).indicator a i ≤ ENNReal.ofReal (K * (1 / 2) ^ j) := by
    intro j
    set x : ℝ := max 1 (2 ^ (j + 1) * a0) with hx
    have hx1 : 1 ≤ x := le_max_left _ _
    have hsub : S j ⊆ {i | P i ∧ Q i ≤ x} := fun i hi => ⟨hi.1, hi.2.2.le.trans (le_max_right _ _)⟩
    obtain ⟨hfinx, hcardx⟩ := hcnt x hx1
    have hfinS : (S j).Finite := hfinx.subset hsub
    have hcardS : ((S j).ncard : ℝ) ≤ A * (Lv * x) ^ O :=
      (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfinx)).trans hcardx
    set bnd : ℝ := A * (Lv * x) ^ O * (2 ^ j * a0) ^ (-M) with hbnd
    have hbnd0 : 0 ≤ bnd := by positivity
    have hai : ∀ i ∈ S j, a i ≤ ENNReal.ofReal bnd := by
      intro i hi
      obtain ⟨hP, hlo, hhi⟩ := hi
      have hQ0 : 0 < 2 ^ j * a0 := by positivity
      have hQPositive : 0 < Q i := lt_of_lt_of_le hQ0 hlo
      refine (hbd i hP).2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hm : max 1 (Q i) ≤ x := max_le_max le_rfl hhi.le
      have e1 : (Lv * max 1 (Q i)) ^ O ≤ (Lv * x) ^ O :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hm (by linarith)) hO
      have e2 : Q i ^ (-M) ≤ (2 ^ j * a0) ^ (-M) :=
        Real.rpow_le_rpow_of_nonpos hQ0 hlo (by linarith)
      calc A * (Lv * max 1 (Q i)) ^ O * Q i ^ (-M) ≤ A * (Lv * x) ^ O * (2 ^ j * a0) ^ (-M) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hA) e2 (by positivity) (by positivity)
        _ = bnd := rfl
    have htsum : ∑' i, (S j).indicator a i = ∑ i ∈ hfinS.toFinset, a i := by
      rw [tsum_eq_sum (s := hfinS.toFinset)]
      · apply Finset.sum_congr rfl
        intro i hi
        exact Set.indicator_of_mem ((Set.Finite.mem_toFinset hfinS).mp hi) a
      · intro i hi
        exact Set.indicator_of_notMem (fun h => hi ((Set.Finite.mem_toFinset hfinS).mpr h)) a
    rw [htsum]
    calc ∑ i ∈ hfinS.toFinset, a i ≤ ∑ _i ∈ hfinS.toFinset, ENNReal.ofReal bnd :=
          Finset.sum_le_sum fun i hi => hai i ((Set.Finite.mem_toFinset hfinS).mp hi)
      _ = ENNReal.ofReal ((S j).ncard * bnd) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            Set.ncard_eq_toFinset_card _ hfinS]
      _ ≤ ENNReal.ofReal (A * (Lv * x) ^ O * bnd) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardS hbnd0)
      _ ≤ ENNReal.ofReal (K * (1 / 2) ^ j) := ENNReal.ofReal_le_ofReal (dyadic_term_le_geometric j hA hLv ha0 hO hM)
  have hgeo : HasSum (fun j : ℕ => K * (1 / 2 : ℝ) ^ j) (K * 2) := by
    have := hasSum_geometric_two.mul_left K
    simpa using this
  calc ∑' i, a i ≤ ∑' j, ∑' i, (S j).indicator a i := h1
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (K * (1 / 2) ^ j) := ENNReal.tsum_le_tsum h2
    _ = ENNReal.ofReal (∑' j : ℕ, K * (1 / 2) ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeo.summable).symm
    _ = ENNReal.ofReal (2 ^ (2 * O + 1) * A ^ 2 * Lv ^ (2 * O) * max 1 y⁻¹ ^ (2 * O) * y ^ M) := by
        rw [hgeo.tsum_eq, hK, hyp359, inv_inv, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
        ring_nf
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
