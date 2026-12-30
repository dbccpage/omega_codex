import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Basic
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace CuspFormRapidDecay₂
open IsDedekindDomain Complex GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.DiagonalGrowthBound
open GeneralLinearForms.Proofs₂.GodementConvolutionBound GeneralLinearForms.Proofs₂.SiegelSetDecayProof GeneralLinearForms.Proofs₂.RoundPart1
open scoped ENNReal Pointwise
theorem main {m : ℕ} (m0 : 0 < m) : BorelJacquet.ConvolutionGrowthAndRapidDecay k m := by
  intro r M α F ker mg
  have hb := s_converseTheoremPreliminaries_St_base
  have hsie := s_Rk_siegelSetReduction
  have hcv := s_KernelsHeckeCharacters_St_cv1
  have hht := s_GodementJacquet_St_ht
  have hht2 := s_GodementJacquet_St_ht2
  obtain ⟨cF, CF, hCF⟩ := mg
  have Ht := hht k m
  have h0 : ∀ g : G k m, 0 ≤ hh g := fun g => zero_le_one.trans (Ht.one g).1
  obtain ⟨C1, C10, hC1⟩ := part1 Ht ker.cont ker.cpt ker.pos.2 hCF
  obtain ⟨cφ, lev, cuφ, -⟩ := hcv k m M α F ker cF
  refine ⟨⟨cφ, C1, hC1⟩, fun cu r' a b => ?_⟩
  replace cuφ := cuφ cu
  have A := hb.bas k
  have L := hb.ln k
  have Cm := hb.cmp k m
  obtain ⟨K, c, cK, hK⟩ := hsie k m
  obtain ⟨-, mD, ⟨R, hR⟩, -⟩ := hb.sa k
  obtain ⟨W, cW, hW⟩ := exists_compact_mem_nhds (1 : G k m)
  have cK' := cK.mul (cW.mul ker.cpt)
  obtain ⟨HK, HK1, hHK⟩ := exists_hh_le_of_isCompact Ht cK
  obtain ⟨H', H'1, hH'⟩ := exists_hh_le_of_isCompact Ht cK'
  obtain ⟨N₀, E, N0, E0, hgeo⟩ := geo A L Cm cK M hR
  have d0 : 0 < Module.finrank ℚ k := Module.finrank_pos
  generalize hP : (r + r') * m * Module.finrank ℚ k = P
  obtain ⟨Cd, δ, δ0, hd⟩ := ker.dif P
  have hU : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} ∈ 𝓝 1 := by
    have : {z : G k m | ∀ j ≤ P, z ^ j ∈ W} = ⋂ j ∈ Finset.range (P + 1), (fun z => z ^ j) ⁻¹' W := by
      ext; simp
    rw [this, Filter.biInter_finset_mem]
    exact fun j _ => (continuous_pow j).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨ε, M', ε0, -, hε⟩ := Cm.nhd' _ hU
  obtain ⟨G0, G00, hG0⟩ := exG E c (Module.finrank ℚ k) (min δ ε) (Nat.cast_pos.2 d0) E0 (lt_min δ0 ε0)
  obtain ⟨c2, hc2, -⟩ := hht2 k m
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = max |a| |b| + c2 * (1 + Real.log HK) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = |CF| * H' ^ r * ((Measure.haar : Measure (G k m)) (K * (W * tsupport α))).toReal := ⟨_, rfl⟩
  have Cc0 : 0 ≤ Cc := by rw [hCc]; positivity
  have iv := fun γ g => cuφ.1 γ g ((hb.mat k _).z0 γ).2.2.2.2.1
  refine ⟨C1 * (3 * Real.exp (m * G0 + c + A0) * HK) ^ (r + r') +
    |Cd| * ((E * Real.exp (2 * c / Module.finrank ℚ k)) ^ P * Real.exp (((r + r' : ℕ) : ℝ) * c)) * Cc * HK ^ r' *
      (3 ^ (r + r') * Real.exp (((r + r' : ℕ) : ℝ) * A0)), fun g hg => ?_⟩
  obtain ⟨γ, x, x1, κ1⟩ := hK g
  refine ⟨γ, ?_⟩
  generalize hκ : (dg fun i => zr k (x i))⁻¹ * (rat γ * g) = κ at κ1
  have hgk := inv_mul_eq_iff_eq_mul.1 hκ
  rw [← iv γ g, hgk]
  have c0 : 0 ≤ c := by linarith [x1 ⟨0, m0⟩ ⟨0, m0⟩ le_rfl]
  have hsum : |∑ i, x i| ≤ A0 := by
    have e := congrArg lnd hgk
    rw [logNormDet_map_mul₂ L, logNormDet_map_mul₂ L, logNormDet_rational_eq_zero₂ L, zero_add, logNormDet_diagonal_real L (hb.mat (Ad k) m)] at e
    have e1 : |lnd κ| ≤ c2 * (1 + Real.log HK) := by
      refine (hc2 κ).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have := Real.log_le_log (lt_of_lt_of_le zero_lt_one (Ht.one κ).1) (hHK κ κ1)
      linarith
    have e2 : |lnd g| ≤ max |a| |b| := abs_le_max_abs_abs hg.1 hg.2
    have e3 : ∑ i, x i = lnd g - lnd κ := by linarith
    rw [e3, hA0]
    exact (abs_sub _ _).trans (add_le_add e2 e1)
  have hT : ∀ B : ℝ, (∀ i j, x i - x j ≤ B) → hh (dg fun i => zr k (x i) : G k m) ≤ 3 * Real.exp (B + A0) := fun B hB =>
    Ht.zr x (B + A0) ((abs_nonneg _).trans (abs_le_of_sub_le_of_abs_sum_le m0 x B A0 hB hsum ⟨0, m0⟩)) (abs_le_of_sub_le_of_abs_sum_le m0 x B A0 hB hsum)
  have hg' : hh ((dg fun i => zr k (x i)) * κ : G k m) ≤ hh (dg fun i => zr k (x i) : G k m) * HK :=
    ((Ht.one _).2.2.2 κ).trans (mul_le_mul_of_nonneg_left (hHK κ κ1) (h0 _))
  by_cases hB : ∀ i j, x i - x j ≤ m * G0 + c
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc ‖cv α F ((dg fun i => zr k (x i)) * κ)‖ * hh ((dg fun i => zr k (x i)) * κ : G k m) ^ r'
        ≤ C1 * hh ((dg fun i => zr k (x i)) * κ : G k m) ^ r * hh ((dg fun i => zr k (x i)) * κ : G k m) ^ r' :=
          mul_le_mul_of_nonneg_right (hC1 _) (pow_nonneg (h0 _) _)
      _ = C1 * hh ((dg fun i => zr k (x i)) * κ : G k m) ^ (r + r') := by rw [pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 _) (hg'.trans ?_) _) C10
          exact mul_le_mul_of_nonneg_right (hT _ hB) (zero_le_one.trans HK1)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by
    by_contra e
    obtain rfl : m = 1 := by omega
    exact hB fun i j => by rw [Subsingleton.elim i j, sub_self]; positivity⟩
  obtain ⟨i, hi⟩ := gap' x x1
  generalize hG : x i.castSucc - x i.succ = Gp at hi
  have G1 : G0 < Gp := by
    by_contra e
    refine hB fun a b => (hi a b).trans ?_
    gcongr
    exact max_le (not_lt.1 e) G00
  rw [max_eq_left (G00.trans G1.le)] at hi
  have V := hb.avg k (Blk (m + 2) (i + 1))
  have X0 : 0 ≤ E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k) := by positivity
  have key : ‖cv α F ((dg fun i => zr k (x i)) * κ)‖ₑ ≤ ENNReal.ofReal (|Cd| * (E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P *
      (Cc * hh (dg fun i => zr k (x i) : G k (m + 2)) ^ r)) := by
    rw [← avg_dif V cφ iv (cuφ.2 (i + 1) i.val.succ_pos (by omega) _) N0 P]
    refine avg_le V mD fun y hy => ?_
    obtain ⟨u, hu, hw⟩ := hgeo κ κ1 x (i + 1) (2 * c - Gp) (fun p => by
      linarith [x1 p.1.1 i.castSucc (Nat.lt_succ_iff.1 p.2.1), x1 i.succ p.1.2 p.2.2]) y hy
    simp only [hw _ lev]
    have hu' := hu.trans (hG0 Gp G1.le)
    refine (core ker.cont ker.cpt cF cK cW _ κ (jE u) κ1 P (hε (jE u)
      ⟨by rw [(Cm.jE u).1]; exact hu'.trans (min_le_right _ _), fun v e => (e trivial).elim, fun v => by
        rw [(Cm.jE u).2 v]; exact ⟨one_mem _, fun a b => by simp⟩⟩)
      (c := |Cd| * (E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P) fun y =>
      (hd u y (hu'.trans (min_le_left _ _))).trans ?_).trans ?_
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (abs_nonneg _)
    · rw [ENNReal.ofReal_mul (p := |Cd| * (E * Real.exp ((2 * c - Gp) / Module.finrank ℚ k)) ^ P) (by positivity)]
      gcongr
      exact (lintegral_compact_translate_le Ht hCF cK' (zero_le_one.trans H'1) hH' _).trans_eq (by rw [hCc])
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by have := h0 (dg fun i => zr k (x i) : G k (m + 2)); positivity)] at key
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← hP] at key ⊢
  exact fin_bd d0 E0 (G00.trans G1.le) (abs_nonneg _) Cc0 (zero_le_one.trans HK1) (h0 _) (hT _ hi) (h0 _) hg' X0 le_rfl key

end CuspFormRapidDecay₂

theorem rapidDecay_holds (hn : 0 < n) :
    ConvolutionGrowthAndRapidDecay k n := by
  exact CuspFormRapidDecay₂.main hn
end GeneralLinearForms.BorelJacquet
