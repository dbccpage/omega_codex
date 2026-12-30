import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.MatrixIntegrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.SharpReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Matrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem tendsto_cofinite_zero_of_finite₂ {I K : Type} [Finite I] [NormedAddCommGroup K] (f : I → K) :
    Tendsto f cofinite (𝓝 0) := by
  rw [Filter.cofinite_eq_bot]
  exact tendsto_bot

theorem isIntegralContinuousCocycle_map {K : Type} [NormedField K] [MulSemiringAction (baseGaloisGroup p) K]
    {I : Type} [Fintype I] [DecidableEq I] (f : ℤ_[p] →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hfix : ∀ (σ : baseGaloisGroup p) x, σ • f x = f x)
    (hcont : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ N ∣ x → ‖f x‖ ≤ ε)
    (Hr : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (hU : isContinuousPadicRep p Hr U) :
    isIntegralContinuousCocycle p Hr (fun σ i j => f (U σ i j)) := by
  refine ⟨fun σ _ => ⟨⟨⟨1, fun i j => hf _⟩, fun j => tendsto_cofinite_zero_of_finite₂ _⟩, fun i j => hf _⟩,
    fun σ hσ τ hτ => ?_, ?_⟩
  · funext i j
    show f (U (σ * τ) i j) = ∑' k, f (U σ i k) * σ • f (U τ k j)
    rw [hU.1 σ hσ τ hτ, Matrix.mul_apply, map_sum, tsum_fintype]
    simp only [map_mul, hfix]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hcont (ε / 2) (half_pos hε)
    have h' : ∀ᶠ σ in 𝓝[(Hr : Set (padicInertiaSubgroup p))] 1, ∀ i j,
        (p : ℤ_[p]) ^ N ∣ U σ i j - (1 : Matrix I I ℤ_[p]) i j :=
      eventually_nhdsWithin_iff.2 ((hU.2 N).mono fun σ h hσ => h hσ)
    filter_upwards [h'] with σ hσ
    have h0 : (0 : ℝ) ≤ ε / 2 := (half_pos hε).le
    have hb : matrixSupNorm ((fun i j => f (U σ i j)) - infiniteIdentityMatrix) ≤ ε / 2 := by
      refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h0) h0
      have e : (((fun i j => f (U σ i j)) - infiniteIdentityMatrix : I → I → K)) i j =
          f (U σ i j - (1 : Matrix I I ℤ_[p]) i j) := by
        simp only [Pi.sub_apply, infiniteIdentityMatrix, Matrix.one_apply, map_sub]
        split_ifs <;> simp
      rw [e]
      exact hN _ (hσ i j)
    have hnn : 0 ≤ matrixSupNorm ((fun i j => f (U σ i j)) - infiniteIdentityMatrix) :=
      Real.iSup_nonneg fun i => Real.iSup_nonneg fun j => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hb.trans_lt (half_lt_self hε)

theorem norm_sub_sharp_padicIntReduction_le {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (n : ℕ) (x : ℤ_[p]) :
    ‖(rankOneBaseCp p).ι x - TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (padicIntReduction p Cb x))‖ ≤
      (p : ℝ)⁻¹ := by
  rw [AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.padicIntReduction_eq_toZMod_val, map_natCast]
  have e2 : (rankOneBaseCp p).ι x - TD.sharp (((PadicInt.toZMod x).val : ℕ) : Cb) =
      ((rankOneBaseCp p).ι x - (((PadicInt.toZMod x).val : ℕ) : ℂ_[p])) +
        -(TD.sharp (((PadicInt.toZMod x).val : ℕ) : Cb) - (((PadicInt.toZMod x).val : ℕ) : ℂ_[p])) := by
    ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_iota_sub_toZMod_val_le x) ?_)
  rw [norm_neg]
  exact AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_sharp_natCast_sub_le TD _

theorem red_cont (Cb : Type) [NormedField Cb] [CharP Cb p] :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ N ∣ x → ‖padicIntReduction p Cb x‖ ≤ ε := by
  intro ε hε
  refine ⟨1, fun x hx => ?_⟩
  obtain ⟨c, rfl⟩ := hx
  rw [map_mul, pow_one, map_natCast, CharP.cast_eq_zero, zero_mul, norm_zero]
  exact hε.le

theorem exists_norm_rankOneBaseCp_le_of_pow_dvd :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ x : ℤ_[p], (p : ℤ_[p]) ^ N ∣ x → ‖(rankOneBaseCp p).ι x‖ ≤ ε := by
  intro ε hε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨N, fun x hx => ?_⟩
  rw [AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow x N).2 (Ideal.mem_span_singleton.2 hx)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at h
  exact h.trans hN.le

theorem existsFramesAtEveryLevel_holds : existsFramesAtEveryLevel p := by
  intro I _ _ _ Hr U hp2 hHo hU
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hUb := isIntegralContinuousCocycle_map p (padicIntReduction p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p))
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_padicIntReduction_le_one _) (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.smul_padicIntReduction _)
    (red_cont p _) Hr U hU
  have hUn := isIntegralContinuousCocycle_map p (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one
    (fun σ x => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x) (exists_norm_rankOneBaseCp_le_of_pow_dvd p) Hr U hU
  obtain ⟨H', c, h1, h2, h3⟩ := AbsoluteGrothendieck.MultivariableSenOperator.TA.exists_isOpen_subgroup_hasFrameAtLevel hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2) I Hr
    (fun σ i j => padicIntReduction p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) (U σ i j)) (fun _ => repMatrixComplexPadic p U) hHo hUb
    (fun _ => hUn) (fun n σ _ i j => norm_sub_sharp_padicIntReduction_le p (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p hp2) n (U σ i j))
  exact ⟨H', c, h1, h2, h3⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
