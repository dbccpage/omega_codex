import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem polyradiusGaussNorm_neg {d : ℕ} (r : ℝ) (f : MvPowerSeries (Fin d) ℂ_[p]) :
    polyradiusGaussNorm (fun _ => r) (-f) = polyradiusGaussNorm (fun _ => r) f := by
  simp only [polyradiusGaussNorm, MvPowerSeries.gaussNorm, map_neg, norm_neg]

theorem gauss_zsmul {d : ℕ} {r : ℝ} (hr : 0 < r) (f : MvPowerSeries (Fin d) ℂ_[p]) {B : ℝ}
    (hB : 0 ≤ B) (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) f ≤ B) (a : ℤ) :
    a • f ∈ tateAlgebraEqualRadius ℂ_[p] d r ∧ polyradiusGaussNorm (fun _ => r) (a • f) ≤ B := by
  refine ⟨(tateAlgebraEqualRadius ℂ_[p] d r).zsmul_mem hf.1 a, ?_⟩
  have hn : ∀ n : ℕ, polyradiusGaussNorm (fun _ => r) (n • f) ≤ B := fun n => by
    have h := sum_mem_and_polyradiusGaussNorm_sum_le p hr (Finset.range n) (fun _ => f) hB fun _ _ => hf
    rw [Finset.sum_const, Finset.card_range] at h
    exact h.2
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩
  · rw [natCast_zsmul]; exact hn n
  · rw [neg_zsmul, natCast_zsmul, polyradiusGaussNorm_neg]; exact hn n

theorem interpS_of_id (hID : SurfaceTraceIdentity p) (hC : SeriesValueWeightSum p) : InterpS_Cut p := by
  classical
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e hL Qs hQs γ V d gt hVo hF
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := hG.1
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨H, hHo, hHH0, hK, -⟩ := hG.2.2.2.2.2 V hVo
  have hKt : actionPreservesSubgroup p ρt H (V.comap pr) := fun σ hσ u => by
    simp only [Subgroup.mem_comap]
    rw [hL.2.2.2.2.2.2.2.1 σ u]
    exact hK σ hσ (pr u)
  have hVto : IsOpen ((V.comap pr : Subgroup Ph) : Set Ph) := hVo.preimage hL.2.2.1
  obtain ⟨a, U, hMod, hA3a, hA3U⟩ :=
    exists_isSemilinearModuleData_fox_matrices (p := p) H0 Ph ρt hG.2.1 hL.1 hL.2.2.2.2.2.2.1 (V.comap pr) H d gt hVto hHo hHH0 hKt hF
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H a U hMod
  set P : ℤ[X] := X * (X - 1) * γ with hPdef
  set N := P.natDegree with hNdef
  have hP0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hPdef]
    simp
  refine ⟨(N : ℝ) * max C 0, fun n => ?_⟩
  obtain ⟨Th, hIsMat, hnorm, hDer⟩ := hTh n
  set c := sharpRootEpsilonSubOne p (by omega) n
  set T := senMatrixSeries p c Th
  have hT : ∀ i k, T i k ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T i k) ≤ (p : ℝ) ^ ((n : ℝ) + max C 0) := fun i k => by
    obtain ⟨h1, h2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 n Th hIsMat i k
    refine ⟨h1, h2.trans (hnorm.trans ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_max_left C 0])
  have hr : 0 < torsionPointRadius p n := torsionRadius_pos n
  set B : ℝ := (p : ℝ) ^ ((N : ℝ) * n + (N : ℝ) * max C 0) with hBdef
  have hB0 : 0 ≤ B := Real.rpow_nonneg hp0.le _
  set tm : ℕ → MvPowerSeries (Fin d) ℂ_[p] := fun i => P.coeff i • Matrix.trace (T ^ i) with htmdef
  have htr : ∀ i : ℕ, 1 ≤ i → Matrix.trace (T ^ i) ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (Matrix.trace (T ^ i)) ≤
        (p : ℝ) ^ ((i : ℝ) * n + i * max C 0) :=
    fun i hi => AbsoluteGrothendieck.SenOperatorFreeProP.BB.gauss_tr_pow_rpow p hr T n (max C 0) hT i hi
  have htm0 : tm 0 = 0 := by rw [htmdef]; simp only; rw [hP0, zero_smul]
  have hmem : ∀ i : ℕ, tm i ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [htm0]; exact Subring.zero_mem _
    · exact (tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)).zsmul_mem (htr i hi1).1 _
  have hterm : ∀ i ∈ Finset.range (N + 1), tm i ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (tm i) ≤ B := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [htm0]
      refine ⟨Subring.zero_mem _, ?_⟩
      have : polyradiusGaussNorm (fun _ => torsionPointRadius p n) (0 : MvPowerSeries (Fin d) ℂ_[p]) = 0 := by
        simp [polyradiusGaussNorm, MvPowerSeries.gaussNorm]
      rw [this]
      exact hB0
    · obtain ⟨h1, h2⟩ := htr i hi1
      refine gauss_zsmul p hr _ hB0 ⟨h1, h2.trans ?_⟩ _
      have hiN : (i : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hC0 : (0 : ℝ) ≤ max C 0 := le_max_right C 0
      nlinarith
  obtain ⟨hfT, hfG⟩ := sum_mem_and_polyradiusGaussNorm_sum_le p hr (Finset.range (N + 1)) tm hB0 hterm
  refine ⟨_, hfT, hfG, fun ψL ψ' hψL hψn hψ' => ?_⟩
  set z : Fin d → ℂ_[p] := fun k => ψL (pr (gt k : Ph)) - 1 with hzdef
  have hz : ∀ k, ‖z k‖ ≤ torsionPointRadius p n := fun k => by
    refine torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) ?_
    rw [hzdef]
    simp only [add_sub_cancel]
    exact hψn _ (gt k).2
  set Tz : Matrix (Fin d) (Fin d) ℂ_[p] := Matrix.of (senMatrixAt p c z Th) with hTzdef
  have hE : evalCpPowerSeries p z (∑ i ∈ Finset.range (N + 1), tm i) =
      ∑ i ∈ Finset.range (N + 1), evalCpPowerSeries p z (tm i) := by
    have h1 : (∑ i ∈ Finset.range (N + 1), tm i) =
        ((∑ i ∈ Finset.range (N + 1),
          (⟨tm i, hmem i⟩ : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) :
          MvPowerSeries (Fin d) ℂ_[p]) := by
      simp
    rw [h1]
    exact map_sum (tateAlgebraEvalHom p hz) (fun i => (⟨tm i, hmem i⟩ : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)))
      (Finset.range (N + 1))
  have hEv : ∀ i : ℕ, evalCpPowerSeries p z (tm i) = ((P.coeff i : ℤ) : ℂ_[p]) * Matrix.trace (Tz ^ i) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [htm0, hP0, Int.cast_zero, zero_mul]
      exact (tateAlgebraEvalHom p hz).map_zero
    · have hm := (htr i hi1).1
      have h3 : tm i = ((P.coeff i • (⟨Matrix.trace (T ^ i), hm⟩ :
          tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) : tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)) :
          MvPowerSeries (Fin d) ℂ_[p]) := by
        rw [htmdef]
        simp
      rw [h3]
      change tateAlgebraEvalHom p hz (P.coeff i • (⟨Matrix.trace (T ^ i), hm⟩ :
          tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n))) = _
      rw [map_zsmul, zsmul_eq_mul]
      congr 1
      change evalCpPowerSeries p z (Matrix.trace (T ^ i)) = _
      exact AbsoluteGrothendieck.SenOperatorFreeProP.BB.ev_tr_pow p hz T (fun i k => (hT i k).1) i
  set fC : ℂ_[p][X] := P.map (algebraMap ℤ ℂ_[p]) with hfCdef
  have hlt : fC.natDegree < N + 1 := Nat.lt_succ_of_le (natDegree_map_le)
  have hA : Matrix.trace (aeval Tz fC) =
      ∑ i ∈ Finset.range (N + 1), ((P.coeff i : ℤ) : ℂ_[p]) * Matrix.trace (Tz ^ i) := by
    rw [aeval_eq_sum_range' hlt, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, hfCdef, coeff_map, smul_eq_mul]
    simp
  have hχ : IsPPowerOrderChar p V (characterToUnitsHom V ψL hψL) := characterToUnitsHom_isChar hψL n hψn
  obtain ⟨m, ks, hW, hcusp⟩ := hC H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th
    ⟨hL, hVo, hF, hHo, hHH0, hKt, hMod, hA3a, hA3U, hIsMat, hDer⟩ (characterToUnitsHom V ψL hψL)
    (characterToUnitsHom_lc hψL) (characterToUnitsHom_pow hψL n hψn)
  have hf0 : fC.eval 0 = 0 := by rw [hfCdef, hPdef]; simp
  have hf1 : fC.eval 1 = 0 := by rw [hfCdef, hPdef]; simp
  have hcz : Matrix.trace (aeval Tz fC) = ∑ l, fC.eval ((ks l : ℤ) : ℂ_[p]) := hcusp fC hf0 hf1
  have hID' : ∀ i ∈ Finset.range (N + 1), ((P.coeff i : ℤ) : ℂ_[p]) *
      ∑ l, ((ks l : ℤ) : ℂ_[p]) ^ i =
      (V.index : ℂ_[p]) * (((P.coeff i : ℤ) : ℂ_[p]) * Qs i ψ') := by
    intro i _
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [hP0]; simp
    · rw [← hID H0 F ρ hG i (Qs i) hi1 (hQs i) V hVo (characterToUnitsHom V ψL hψL) hχ ψ'
        (inv_isChr hψL ψ' hψ') (apply_eq_characterToUnitsHom_inv hψL ψ' hψ') m ks hW]
      ring
  rw [hE, Finset.sum_congr rfl fun i _ => hEv i, ← hA]
  change Matrix.trace (aeval Tz fC) = _
  rw [hcz]
  simp_rw [eval_eq_sum_range' hlt]
  rw [Finset.sum_comm]
  simp_rw [hfCdef, coeff_map, ← Finset.mul_sum]
  simp only [eq_intCast]
  rw [Finset.sum_congr rfl hID', ← Finset.mul_sum]
  congr 1
  rw [PolynomialMomentCombination, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, ← hPdef]
  symm
  refine Finset.sum_subset (supp_subset_range_natDegree_succ (p := P)) fun i _ hi => ?_
  rw [notMem_support_iff.1 hi]
  simp

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
