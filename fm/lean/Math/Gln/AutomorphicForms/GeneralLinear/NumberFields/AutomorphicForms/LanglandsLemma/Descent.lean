import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsLemma.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.LinearCombinations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem shiftedCuspFormSplitting_of_nonvanishingPairing : ConverseTheoremPreliminaries.St_base → St_ht → AllBlockMatrixIdentities → TwistedEigenformNonvanishingPairing → ConstantTermPairingProperties → DescentSatakeParameters → ShiftedCuspFormSplitting := by
  intro hb ht hbl nv dn1 dn2 k _ _ _ i l r z c w a Θ hi hw hz h1 hr hP hcu hsat
  have B := hbl (Ad k) i l
  have hMG : HasModerateGrowthOfOrder r fun x : G k i => Θ (bl x (1 : G k l)) := by
    obtain ⟨hc, C, hC⟩ := hr
    refine ⟨hc.comp (continuous_blockDiag_left (1 : G k l)), |C| * hh (1 : G k l) ^ r, fun x => (hC _).trans ?_⟩
    have e1 : hh (bl x (1 : G k l)) ^ r ≤ (hh x * hh (1 : G k l)) ^ r := pow_le_pow_left₀ (adelicHeight_nonneg ht _) ((ht k i).bl l x 1) r
    calc C * hh (bl x (1 : G k l)) ^ r ≤ |C| * (hh x * hh (1 : G k l)) ^ r :=
          mul_le_mul (le_abs_self C) e1 (pow_nonneg (adelicHeight_nonneg ht _) r) (abs_nonneg C)
      _ = |C| * hh (1 : G k l) ^ r * hh x ^ r := by rw [mul_pow]; ring
  have descentField1 : ∀ g : G k i, Θ (bl (blockScalarDiagonal i z * g) (1 : G k l)) = c * Θ (bl g (1 : G k l)) := by
    intro g
    have : bl (blockScalarDiagonal i z * g) (1 : G k l) = blockScalarDiagonal i z * bl g (1 : G k l) := by rw [B.diagonalEqBlock z, ← B.mul.2, one_mul]
    rw [this, hP.2.2]
  have hD0 : (fun x : G k i => Θ (bl x (1 : G k l))) ≠ 0 := fun h => h1 ((congrArg Θ B.mul.1).symm.trans (congrFun h 1))
  obtain ⟨y₀, S, b, ω, e, hCp, hV, hint⟩ := nv k i r z w c _ hi hw hz hMG hcu hD0 descentField1
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (y : ℂ) + (l : ℂ) / 2 = y₀ := ⟨y₀ - l / 2, by push_cast; ring⟩
  have hC : CentralExponentRelation i l z c w y ω := ⟨hi, hw, hz, hCp.2.2.2.1, by rw [hy, ← hCp.2.2.2.2]; simp⟩
  have hne : dn w y e Θ ≠ 0 := fun h => by
    have h2 := congrFun h 1
    simp only [dn, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at h2
    apply hint
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [dnI, hy]
  have he0 : e ≠ 0 := by
    rintro rfl; apply hne; funext d; simp [dn, dnI]
  have he : IsCuspForm e := (hb.cusp k i e).2 hV.mg.1 hV.sp.1 (fun t => ⟨ω t, hV.sp.2.1 t⟩)
    (hV.mg.2.imp fun C hC g => by simpa using hC g) he0
  obtain ⟨r', hr'⟩ := dn1 k i l r z c w y ω hC
  obtain ⟨-, hmg, hq, -⟩ := hr' Θ e hr hP hV.mg.1 hV.sp.1.1 hV.rd hV.sp.2.1
  refine ⟨⟨i, hi, e, he⟩, y, b, fun v => a v - (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ)), dn w y e Θ, ⟨hne, ⟨r', hmg⟩, hq, ?_⟩, ?_⟩
  · filter_upwards [S.eventually_cofinite_notMem, hsat] with v hv hs
    have H := dn2 k i l r z c w y ω Θ e S b v (a v) hC hr hP hV hv hs
    exact H.2 (H.1 hne)
  · filter_upwards [S.eventually_cofinite_notMem, hsat] with v hv hs
    have H := dn2 k i l r z c w y ω Θ e S b v (a v) hC hr hP hV hv hs
    exact ⟨hV.sp.2.2 v fun h => hv (Finset.mem_coe.1 h), (add_tsub_cancel_of_le (H.1 hne)).symm⟩

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
