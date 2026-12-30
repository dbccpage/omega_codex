import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Main

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenDataFromTilt.Claim AbsoluteGrothendieck.SenOperatorRankOne.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section M

variable {J : Type} [Fintype J] [Nonempty J]

theorem h2c_app_add (X Y : nullColMatrix ℂ_[p] J) (s : J → ℂ_[p]) :
    infiniteMatrixMulVec p (X + Y).1 s = infiniteMatrixMulVec p X.1 s + infiniteMatrixMulVec p Y.1 s := by
  funext i
  simp [infiniteMatrixMulVec, tsum_fintype, add_mul, Finset.sum_add_distrib]

theorem h2c_app_sub (X Y : nullColMatrix ℂ_[p] J) (s : J → ℂ_[p]) :
    infiniteMatrixMulVec p (X - Y).1 s = infiniteMatrixMulVec p X.1 s - infiniteMatrixMulVec p Y.1 s := by
  funext i
  simp [infiniteMatrixMulVec, tsum_fintype, sub_mul, Finset.sum_sub_distrib]

theorem h2c_app_zero (s : J → ℂ_[p]) : infiniteMatrixMulVec p (0 : nullColMatrix ℂ_[p] J).1 s = 0 := by
  funext i
  simp [infiniteMatrixMulVec]

theorem h2c_app_scal (a : ℂ_[p]) (s : J → ℂ_[p]) :
    infiniteMatrixMulVec p (nullColScalarMatrix a : nullColMatrix ℂ_[p] J).1 s = a • s := by
  classical
  funext i
  simp only [infiniteMatrixMulVec, tsum_fintype, nullColScalarMatrix_val_apply, infiniteIdentityMatrix, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, mul_one]

theorem h2c_app_one (s : J → ℂ_[p]) : infiniteMatrixMulVec p (1 : nullColMatrix ℂ_[p] J).1 s = s := by
  have h1 : (1 : nullColMatrix ℂ_[p] J) = nullColScalarMatrix 1 := (scalarMatrixHom (p := p) (J := J)).map_one.symm
  rw [h1, h2c_app_scal, one_smul]

theorem h2c_app_mul (X Y : nullColMatrix ℂ_[p] J) (s : J → ℂ_[p]) :
    infiniteMatrixMulVec p (X * Y).1 s = infiniteMatrixMulVec p X.1 (infiniteMatrixMulVec p Y.1 s) := by
  funext i
  simp only [infiniteMatrixMulVec, tsum_fintype, nullColMatrix_val_mul, tsumMatrixMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem h2c_app_cont (s : J → ℂ_[p]) :
    Continuous fun X : nullColMatrix ℂ_[p] J => infiniteMatrixMulVec p X.1 s := by
  refine continuous_pi fun i => ?_
  simp only [infiniteMatrixMulVec, tsum_fintype]
  exact continuous_finsetSum _ fun j _ => (nullColMatrix_continuous_entry i j).mul continuous_const

def matricesMappingInto (S : Submodule ℂ_[p] (J → ℂ_[p])) (c : J → ℂ_[p]) : Set (nullColMatrix ℂ_[p] J) :=
  {X | (∀ s ∈ S, infiniteMatrixMulVec p X.1 s ∈ S) ∧ infiniteMatrixMulVec p X.1 c ∈ S}

variable (S : Submodule ℂ_[p] (J → ℂ_[p])) (c : J → ℂ_[p])

theorem matricesMappingInto_closed : IsClosed (matricesMappingInto p S c) := by
  have hS : IsClosed (S : Set (J → ℂ_[p])) := Submodule.closed_of_finiteDimensional S
  have e : matricesMappingInto p S c = (⋂ s : S, (fun X : nullColMatrix ℂ_[p] J => infiniteMatrixMulVec p X.1 (s : J → ℂ_[p])) ⁻¹'
      (S : Set (J → ℂ_[p]))) ∩ (fun X : nullColMatrix ℂ_[p] J => infiniteMatrixMulVec p X.1 c) ⁻¹' (S : Set (J → ℂ_[p])) := by
    ext X
    simp [matricesMappingInto]
  rw [e]
  exact (isClosed_iInter fun s => hS.preimage (h2c_app_cont p _)).inter
    (hS.preimage (h2c_app_cont p c))

theorem matricesMappingInto_zero : (0 : nullColMatrix ℂ_[p] J) ∈ matricesMappingInto p S c :=
  ⟨fun s _ => by rw [h2c_app_zero]; exact S.zero_mem, by rw [h2c_app_zero]; exact S.zero_mem⟩

theorem matricesMappingInto_add {X Y : nullColMatrix ℂ_[p] J} (hX : X ∈ matricesMappingInto p S c)
    (hY : Y ∈ matricesMappingInto p S c) : X + Y ∈ matricesMappingInto p S c :=
  ⟨fun s hs => by rw [h2c_app_add]; exact S.add_mem (hX.1 s hs) (hY.1 s hs),
    by rw [h2c_app_add]; exact S.add_mem hX.2 hY.2⟩

theorem matricesMappingInto_sub {X Y : nullColMatrix ℂ_[p] J} (hX : X ∈ matricesMappingInto p S c)
    (hY : Y ∈ matricesMappingInto p S c) : X - Y ∈ matricesMappingInto p S c :=
  ⟨fun s hs => by rw [h2c_app_sub]; exact S.sub_mem (hX.1 s hs) (hY.1 s hs),
    by rw [h2c_app_sub]; exact S.sub_mem hX.2 hY.2⟩

theorem matricesMappingInto_mul {X Y : nullColMatrix ℂ_[p] J} (hX : X ∈ matricesMappingInto p S c)
    (hY : Y ∈ matricesMappingInto p S c) : X * Y ∈ matricesMappingInto p S c :=
  ⟨fun s hs => by rw [h2c_app_mul]; exact hX.1 _ (hY.1 s hs),
    by rw [h2c_app_mul]; exact hX.1 _ hY.2⟩

theorem matricesMappingInto_scal (a : ℂ_[p]) {X : nullColMatrix ℂ_[p] J} (hX : X ∈ matricesMappingInto p S c) :
    nullColScalarMatrix a * X ∈ matricesMappingInto p S c :=
  ⟨fun s hs => by rw [h2c_app_mul, h2c_app_scal]; exact S.smul_mem a (hX.1 s hs),
    by rw [h2c_app_mul, h2c_app_scal]; exact S.smul_mem a hX.2⟩

theorem matricesMappingInto_pow {X : nullColMatrix ℂ_[p] J} (hX : X ∈ matricesMappingInto p S c) (k : ℕ) :
    X ^ (k + 1) ∈ matricesMappingInto p S c := by
  induction k with
  | zero => rw [zero_add, pow_one]; exact hX
  | succ k ih => rw [pow_succ]; exact matricesMappingInto_mul p S c ih hX

theorem matricesMappingInto_tsum (f : ℕ → nullColMatrix ℂ_[p] J) (hf : ∀ k, f k ∈ matricesMappingInto p S c) :
    ∑' k, f k ∈ matricesMappingInto p S c := by
  by_cases hs : Summable f
  · refine (matricesMappingInto_closed p S c).mem_of_tendsto hs.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n => ?_)
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact matricesMappingInto_zero p S c
    | succ n ih => rw [Finset.sum_range_succ]; exact matricesMappingInto_add p S c ih (hf n)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact matricesMappingInto_zero p S c

end M

section Est

variable {J : Type} [Fintype J] [Nonempty J]

theorem h2c_lam_le (k : ℕ) : ‖logSeriesCoeff (p := p) k‖ ≤ (k : ℝ) + 1 :=
  norm_div_natCast_succ_le (p := p) _ (alg_le_one _) k

theorem h2c_nat (k : ℕ) : k + 2 ≤ 2 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]
    omega

theorem h2c_kappa (hp3 : 3 ≤ p) (k : ℕ) : ((k : ℝ) + 2) * ((p : ℝ)⁻¹) ^ (k + 1) ≤ 2 / 3 := by
  have h1 : ((k : ℝ) + 2) ≤ 2 * 3 ^ k := by exact_mod_cast h2c_nat k
  have h2 : (3 : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ (k + 1) :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp3) _
  have h3 : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ h3]
  calc (k : ℝ) + 2 ≤ 2 * 3 ^ k := h1
    _ = 2 / 3 * 3 ^ (k + 1) := by ring
    _ ≤ 2 / 3 * (p : ℝ) ^ (k + 1) := by gcongr

theorem h2c_pow_sub {r : ℝ} (hr : 0 ≤ r) (T X : nullColMatrix ℂ_[p] J) (hT : ‖T‖ ≤ r)
    (hX : ‖X‖ ≤ r) (n : ℕ) : ‖T ^ (n + 1) - X ^ (n + 1)‖ ≤ r ^ n * ‖T - X‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : T ^ (n + 1 + 1) - X ^ (n + 1 + 1) =
        T ^ (n + 1) * (T - X) + (T ^ (n + 1) - X ^ (n + 1)) * X := by
      rw [pow_succ T (n + 1), pow_succ X (n + 1), mul_sub, sub_mul]
      abel
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖T ^ (n + 1) * (T - X)‖ ≤ ‖T ^ (n + 1)‖ * ‖T - X‖ := norm_mul_le _ _
        _ ≤ r ^ (n + 1) * ‖T - X‖ := by
          gcongr
          exact (norm_pow_le T (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hT _)
    · calc ‖(T ^ (n + 1) - X ^ (n + 1)) * X‖ ≤ ‖T ^ (n + 1) - X ^ (n + 1)‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ (r ^ n * ‖T - X‖) * r := by gcongr
        _ = r ^ (n + 1) * ‖T - X‖ := by ring

def logSeriesHigherTerms (X : nullColMatrix ℂ_[p] J) : nullColMatrix ℂ_[p] J :=
  ∑' k : ℕ, nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) * X ^ (k + 2)

theorem h2c_term_le {r : ℝ} (_hr : 0 ≤ r) (X : nullColMatrix ℂ_[p] J) (hX : ‖X‖ ≤ r) (k : ℕ) :
    ‖nullColScalarMatrix (logSeriesCoeff (p := p) k) * X ^ (k + 1)‖ ≤ ((k : ℝ) + 1) * r ^ (k + 1) := by
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_nullColScalarMatrix_le_norm _).trans (h2c_lam_le p k))
    ((norm_pow_le X _).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)) (norm_nonneg _) (by positivity))

theorem h2c_Lam_summable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (X : nullColMatrix ℂ_[p] J)
    (hX : ‖X‖ ≤ r) : Summable fun k : ℕ => nullColScalarMatrix (logSeriesCoeff (p := p) k) * X ^ (k + 1) :=
  Summable.of_norm_bounded (summable_succ_mul_pow_succ hr hr1) (h2c_term_le p hr X hX)

theorem h2c_Lam_eq {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (X : nullColMatrix ℂ_[p] J)
    (hX : ‖X‖ ≤ r) : matrixLogSeries X = X + logSeriesHigherTerms p X := by
  unfold matrixLogSeries logSeriesHigherTerms
  rw [(h2c_Lam_summable p hr hr1 X hX).tsum_eq_zero_add]
  have hl : logSeriesCoeff (p := p) 0 = 1 := by simp [logSeriesCoeff]
  have h1 : (nullColScalarMatrix (1 : ℂ_[p]) : nullColMatrix ℂ_[p] J) = 1 := (scalarMatrixHom (p := p) (J := J)).map_one
  rw [hl, h1, one_mul, zero_add, pow_one]

theorem h2c_contr (hp3 : 3 ≤ p) (T X : nullColMatrix ℂ_[p] J) (hT : ‖T‖ ≤ (p : ℝ)⁻¹)
    (hX : ‖X‖ ≤ (p : ℝ)⁻¹) : ‖logSeriesHigherTerms p T - logSeriesHigherTerms p X‖ ≤ 2 / 3 * ‖T - X‖ := by
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
  have hs : ∀ Z : nullColMatrix ℂ_[p] J, ‖Z‖ ≤ (p : ℝ)⁻¹ →
      Summable fun k : ℕ => nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) * Z ^ (k + 2) := fun Z hZ =>
    (summable_nat_add_iff 1).mpr (h2c_Lam_summable p hr0 hr1 Z hZ)
  unfold logSeriesHigherTerms
  rw [← (hs T hT).tsum_sub (hs X hX)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
  rw [← mul_sub]
  calc ‖nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) * (T ^ (k + 2) - X ^ (k + 2))‖
      ≤ ‖(nullColScalarMatrix (logSeriesCoeff (p := p) (k + 1)) : nullColMatrix ℂ_[p] J)‖ * ‖T ^ (k + 2) - X ^ (k + 2)‖ :=
        norm_mul_le _ _
    _ ≤ ((k : ℝ) + 2) * (((p : ℝ)⁻¹) ^ (k + 1) * ‖T - X‖) := by
        refine mul_le_mul ?_ (h2c_pow_sub p hr0 T X hT hX (k + 1)) (norm_nonneg _) (by positivity)
        refine (norm_nullColScalarMatrix_le_norm _).trans ((h2c_lam_le p (k + 1)).trans (le_of_eq ?_))
        push_cast; ring
    _ = (((k : ℝ) + 2) * ((p : ℝ)⁻¹) ^ (k + 1)) * ‖T - X‖ := by ring
    _ ≤ 2 / 3 * ‖T - X‖ := by gcongr; exact h2c_kappa p hp3 k

theorem logSeriesHigherTerms_zero : logSeriesHigherTerms p (0 : nullColMatrix ℂ_[p] J) = 0 := by
  unfold logSeriesHigherTerms
  simp

theorem logSeriesHigherTerms_mem (S : Submodule ℂ_[p] (J → ℂ_[p])) (c : J → ℂ_[p]) {X : nullColMatrix ℂ_[p] J}
    (hX : X ∈ matricesMappingInto p S c) : logSeriesHigherTerms p X ∈ matricesMappingInto p S c :=
  matricesMappingInto_tsum p S c _ fun k => matricesMappingInto_scal p S c _ (matricesMappingInto_pow p S c hX (k + 1))

end Est

theorem logStableImpPowStable_holds : logStableImpPowStable p := by
  intro J _ _ Y1 Λ hp2 hY hlim S hSΛ c hc a
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
  set T := Y1 - 1 with hTdef
  have hT1 : ‖T‖ < 1 := lt_of_le_of_lt hY hr1
  have hne : (𝓝[≠] (0 : ℤ_[p])).NeBot := by
    have ht : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ (n + 1)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have hpn : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact hr1
        exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpn).comp (tendsto_add_atTop_nat 1)
      · exact pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact ht.neBot
  have hΛ : Λ = matrixLogSeries T := by
    have h1 := tendsto_matrixPadicPow_diffQuotient_log (p := p) Y1 hT1
    have hd : Tendsto (fun _ : ℤ_[p] => ‖Λ - matrixLogSeries T‖) (𝓝[≠] 0) (𝓝 0) := by
      have h2 := h1.add hlim
      rw [zero_add] at h2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
      have := norm_sub_le (nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y1 x - 1) - matrixLogSeries T)
        (nullColScalarMatrix (((x : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y1 x - 1) - Λ)
      rw [sub_sub_sub_cancel_left] at this
      exact this
    have := tendsto_nhds_unique tendsto_const_nhds hd
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hLT : Λ = T + logSeriesHigherTerms p T := by rw [hΛ]; exact h2c_Lam_eq p hr0 hr1 T hY
  have hΛn : ‖Λ‖ ≤ (p : ℝ)⁻¹ := by rw [hΛ]; exact (matrixLogSeries_norm T hY).trans hY
  have hΛF : Λ ∈ matricesMappingInto p S c := ⟨hSΛ, hc⟩
  let X : ℕ → nullColMatrix ℂ_[p] J := fun n => Nat.rec 0 (fun _ Xn => Λ - logSeriesHigherTerms p Xn) n
  have hX0 : X 0 = 0 := rfl
  have hXs : ∀ n, X (n + 1) = Λ - logSeriesHigherTerms p (X n) := fun n => rfl
  have hind : ∀ n, X n ∈ matricesMappingInto p S c ∧ ‖X n‖ ≤ (p : ℝ)⁻¹ ∧
      ‖X n - T‖ ≤ (2 / 3 : ℝ) ^ n * ‖T‖ := by
    intro n
    induction n with
    | zero =>
      rw [hX0]
      exact ⟨matricesMappingInto_zero p S c, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hD := h2c_contr p hp3 T (X n) hY h2
      have hD0 := h2c_contr p hp3 (X n) 0 h2 (by simp)
      rw [logSeriesHigherTerms_zero, sub_zero, sub_zero] at hD0
      refine ⟨?_, ?_, ?_⟩
      · rw [hXs]
        exact matricesMappingInto_sub p S c hΛF (logSeriesHigherTerms_mem p S c h1)
      · rw [hXs]
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hΛn ?_)
        rw [norm_neg]
        calc ‖logSeriesHigherTerms p (X n)‖ ≤ 2 / 3 * ‖X n‖ := hD0
          _ ≤ 1 * (p : ℝ)⁻¹ := by gcongr; all_goals norm_num
          _ = (p : ℝ)⁻¹ := one_mul _
      · rw [hXs]
        have e : Λ - logSeriesHigherTerms p (X n) - T = logSeriesHigherTerms p T - logSeriesHigherTerms p (X n) := by
          rw [hLT]; abel
        rw [e, pow_succ]
        calc ‖logSeriesHigherTerms p T - logSeriesHigherTerms p (X n)‖ ≤ 2 / 3 * ‖T - X n‖ := hD
          _ = 2 / 3 * ‖X n - T‖ := by rw [norm_sub_rev]
          _ ≤ 2 / 3 * ((2 / 3 : ℝ) ^ n * ‖T‖) := by gcongr
          _ = (2 / 3 : ℝ) ^ n * (2 / 3) * ‖T‖ := by ring
  have hXT : Tendsto X atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hg : Tendsto (fun n : ℕ => (2 / 3 : ℝ) ^ n * ‖T‖) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (2 / 3 : ℝ) < 1)).mul_const ‖T‖
      rwa [zero_mul] at this
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hind n).2.2) hg
  have hTF : T ∈ matricesMappingInto p S c :=
    (matricesMappingInto_closed p S c).mem_of_tendsto hXT (Eventually.of_forall fun n => (hind n).1)
  have hsub := binomialSeriesEval_sub_one (p := p) (padicScalarMatrixHom (J := J)) (fun x => padicScalarMatrixHom_le_one x) hT1 a
  have hmem : matrixPadicPow p Y1 a - 1 ∈ matricesMappingInto p S c := by
    rw [matrixPadicPow_eq_binomialSeriesEval, ← hTdef, hsub]
    exact matricesMappingInto_tsum p S c _ fun k => matricesMappingInto_scal p S c _ (matricesMappingInto_pow p S c hTF k)
  have := hmem.2
  rw [h2c_app_sub, h2c_app_one] at this
  exact this

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
