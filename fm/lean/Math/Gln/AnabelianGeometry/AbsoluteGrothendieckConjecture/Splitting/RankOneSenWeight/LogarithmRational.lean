import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RankOneSenWeight.Logarithm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.FactorizationTheorem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing

set_option linter.unusedSimpArgs false
namespace AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
open AbsoluteGrothendieck.OpenSubgroupModule.Sec
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_of_eventually {P : padicInertiaSubgroup p → Prop} (hP : ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), P σ) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H, P σ := by
  obtain ⟨S, hS, hSo, h1⟩ := eventually_nhds_iff.1 hP
  obtain ⟨H, hH, -, hHS⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.exists_openSubgroup_inertia_subset p (H0 := ⊤) isOpen_univ (Subtype.val ⁻¹' S)
    (hSo.preimage continuous_subtype_val) h1
  exact ⟨H, hH, fun σ hσ => hS σ (hHS ⟨σ, trivial⟩ hσ)⟩

theorem eventually_norm_sub_one_lt_of_tendsto {e : padicInertiaSubgroup p → ℂ_[p]} (he : Tendsto e (𝓝 1) (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), ‖e σ - 1‖ < ε :=
  (tendsto_iff_norm_sub_tendsto_zero.1 he).eventually (eventually_lt_nhds hε)

theorem derivative_eq_senWeight (hp3 : 3 ≤ p) {e : padicInertiaSubgroup p → ℂ_[p]} {y t w : ℂ_[p]} (hy : y ≠ 0)
    (hd : hasCyclotomicDeriv (fun σ : padicInertiaSubgroup p => e σ * σ • y) y (t * y)) (he : Tendsto e (𝓝 1) (𝓝 1))
    (hw : DeterminantFactorization.HasSenWeight p (fun σ => padicLogSeries p (e σ)) w) : t = w := by
  have hp : p ≠ 2 := by omega
  have S := DeterminantFactorization.senWeightRules_holds p hp
  have hc : Continuous fun σ : padicInertiaSubgroup p => σ • y * y⁻¹ :=
    ((continuous_padicAbsGalois_orbit y).comp continuous_subtype_val).mul continuous_const
  have hc1 : Tendsto (fun σ : padicInertiaSubgroup p => σ • y * y⁻¹) (𝓝 1) (𝓝 1) := by
    have := hc.tendsto 1
    rwa [show (1 : padicInertiaSubgroup p) • y = y from one_smul (padicAbsGaloisGroup p) y, mul_inv_cancel₀ hy] at this
  have h0 : DeterminantFactorization.HasSenWeight p (fun σ => padicLogSeries p (σ • y * y⁻¹)) ((0 : ℤ) : ℂ_[p]) :=
    S.2.2.2.2.2.2.2 _ 0 y ⊤ isOpen_univ hy fun σ _ => by
      rw [chiPow_eq, zpow_zero, one_mul, inv_mul_cancel_right₀ hy]
  obtain ⟨H, c, oH, hH⟩ := (S.2.2.2.1 _ _ _ _ hw h0).1
  obtain ⟨K, oK, hK⟩ := exists_open_subgroup_of_eventually ((eventually_norm_sub_one_lt_of_tendsto he one_pos).and (eventually_norm_sub_one_lt_of_tendsto hc1 one_pos))
  have h1 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_const (p := p) y⁻¹) hd
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hy, zero_mul, zero_add] at h1
  have h2 := padicLogSeries_PD_zero_of_PD_one h1
  have h3 := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_const (p := p) (-w)) (padicLogSeries_PD_zero_of_PD_one (hasCyclotomicDeriv_cyclotomic_zpow (p := p) 1))
  have h4 := hasCyclotomicDeriv_add (hasCyclotomicDeriv_add h2 h3) (hasCyclotomicDeriv_const (p := p) c)
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, zero_mul] at h4
  have h5 := sc_D0 hp3 (hasCyclotomicDeriv_congr (K := H ⊓ K) (oH.inter oK) (fun σ hσ => ?_) h4)
  · have : y⁻¹ * (t * y) = t := by field_simp
    rw [this] at h5
    push_cast at h5
    linear_combination h5
  · have e1 := hH σ hσ.1
    have e2 : y⁻¹ * (e σ * σ • y) = e σ * (σ • y * y⁻¹) := by ring
    rw [e2, LogMul_thm _ _ (hK σ hσ.2).1 (hK σ hσ.2).2, zpow_one]
    push_cast at e1
    linear_combination e1

theorem exists_padic_eq_padicLogSeries {c : ℤ_[p]} (hc : ‖(rankOneBaseCp p).ι c - 1‖ < 1) :
    ∃ l : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] l = padicLogSeries p ((rankOneBaseCp p).ι c) := by
  have hI : Isometry (algebraMap ℚ_[p] ℂ_[p]) := AddMonoidHomClass.isometry_of_norm _ padicComplex_norm_algebraMap
  have hcl : IsClosed (Set.range (algebraMap ℚ_[p] ℂ_[p])) := hI.isClosedEmbedding.isClosed_range
  rw [padicLogSeries_eq hc]
  refine hcl.mem_of_tendsto (summable_logOneAddCoeff_mul_pow hc).hasSum (Eventually.of_forall fun s => ?_)
  refine (algebraMap ℚ_[p] ℂ_[p]).fieldRange.sum_mem fun k _ => ?_
  refine mul_mem ?_ (pow_mem (sub_mem (RingHom.mem_fieldRange.2 ⟨(c : ℚ_[p]), (GaussFieldAbelConverse.Ch.rankOneBaseCp_iota c).symm⟩) (one_mem _)) _)
  unfold logOneAddCoeff
  split_ifs
  · exact zero_mem _
  · exact div_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _)

end
end AbsoluteGrothendieck.WeightTowerSplitting.RankOneSenWeight
