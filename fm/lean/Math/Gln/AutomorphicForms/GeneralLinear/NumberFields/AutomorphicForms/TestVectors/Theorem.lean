import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.WhittakerFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Omega
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.TestVectors.Counting
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNorms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.ArchimedeanNewvectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LastRowDerivatives

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces IsWhittakerTypeWeight)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass Ofs)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (comm1)
open GeneralLinearForms.Proofs₂.LocalLevelBoundColumnInvariance (eqv rinv)
open GeneralLinearForms.Proofs₂.TestFunctionGauge (uni_inv uni_mul)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (gv_up_comm ginf_up_comm uni_up)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem main (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : TestVectorTheorem k := by
  intro U
  have li := s_lie k
  have nb := sobolevNormRules_holds k li
  have co' := s_cond k li
  have sy := s_sym k U li
  have bu := s_bump k li nb
  have L := adelic_analysis_logarithm_statement k
  refine ⟨co', fun m S un => ?_⟩
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨N, hN, sp⟩ := s_space k U co' sy m S D hD un
  obtain ⟨b₁, C₁, be⟩ := s_best k li nb bu (s_row k) m
  obtain ⟨b₂, C₂, al⟩ := s_all k li nb m S D N b₁ hD un hN
  obtain ⟨b₃, C₃, om⟩ := s_omega k li nb (s_count k) m N b₂ C₁ (TestVectorModel.univ hN)
  obtain ⟨W, sh⟩ := shape (k := k) m
  obtain ⟨δ, M₀, δ0, -, hδ⟩ := (adelicAnalysis_aux_three_holds k m).nhd' _ (reduction_theory_aux_two k m).nhd
  refine ⟨b₃ + 1, N, W, hN, fun ε hε => ?_⟩
  obtain ⟨B, ρ, C₄, bm, bu⟩ := bu m m le_rfl _ (lt_min hε δ0)
  refine ⟨_, fun r => Real.exp (-ln N) + |C₄ r * C₁ (ρ r)| + |C₃ * C₂ * C₁ 0 * C₁ b₁|, weight hD bm (min_le_left ..) fun σ e => hδ _
    ⟨by rw [((adelicAnalysis_aux_three_holds k m).jE σ).1]; exact e.trans (min_le_right ..), fun _ e => absurd trivial e, fun v => by simp [((adelicAnalysis_aux_three_holds k m).jE σ).2]⟩,
    fun h φ₀ h₀ α hf => ⟨co'.ex _ S (par_eigen hf), fun a l C => ?_⟩⟩
  obtain ⟨-, t, ht, bx, ec⟩ := sy _ S a l (par_eigen hf) C
  obtain ⟨uα, η, V, hη, hV, mem, ex, all⟩ := sp _ _ _ α a l t hf C ht
  obtain ⟨w, hw, w₁, hw₁, sw, sw₁, half, nw, dom⟩ := be V l _ hV (fun φ hφ => (all φ hφ).2.2) ht.1 bx.1 ex
  have cw : IsSmoothCuspidalOfLevel N t w := ⟨((mem w).1 hw).1.1, sw, bx, (all w hw).1⟩
  have low := om η t _ w hη ((mem w).1 hw).1.2.1 cw half (fun r => (nw r).1) (al η α t _ _ w uα ((mem w).1 hw).1 cw (nw b₁).1
    (mul_nonneg ((norm_nonneg _).trans (nb.mono _ _ 0 _ 1 _ _ _ (nw 0).1 le_rfl le_rfl norm_one.le).1) (norm_nonneg _))
    fun φ A hφ => dom φ A ((mem φ).2 hφ))
  obtain ⟨φ, h₁, s₁, e₁, n₁⟩ := bu V w₁ hV hw₁ sw₁
  have e₂ : ∀ g, glInfiniteComponent g = 1 → co 1 0 φ g = co 1 0 w₁ g := fun g hg => by simpa [bm.one] using e₁ 1 g hg
  rw [← e₂ 1 (map_one _), ec] at low
  have x0 : co 1 0 φ 1 ≠ 0 := fun e => by rw [e] at low; norm_num at low
  have H := (mem φ).1 h₁
  have n0 : ⇑φ ≠ 0 := fun e => by
    obtain ⟨T, -, hT⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
    exact x0 (by rw [← hT, show φ = 0 from DFunLike.coe_injective e]; simp)
  have c1 := one_le_analyticConductor S a l 0
  have eN := (Real.exp_pos (-ln N)).le
  have nφ : ∀ r, IsSobolevNormLe r (pinf t.val) (Real.exp (-ln N) + |C₄ r * C₁ (ρ r)| + |C₃ * C₂ * C₁ 0 * C₁ b₁|) φ := fun r L a b =>
    (n₁ r _ _ bx.1 (nw _).2 L a b).trans ((le_abs_self _).trans (by linarith [abs_nonneg (C₃ * C₂ * C₁ 0 * C₁ b₁)]))
  obtain ⟨u, u1, u2⟩ := exists_fin t
  have u3 : ∀ v ∉ S, ‖pv v u.val‖ = 1 := fun v hv => by simp [u2, ht.2, hv]
  refine ⟨φ, ⟨(adelicAnalysis_cusp_holds k _ _).2 φ.continuous H.1.1 (fun z => ⟨_, H.1.2.1 z⟩) ⟨_, φ.norm_coe_le_norm⟩ n0,
    S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, H.1.2.2 v hv⟩, H.3⟩, sh S D η α B φ hD un hη uα H s₁ x0 fun x g hg => by rw [e₁ x g hg, e₂ g hg],
    ⟨N * u, ⟨by simp [hN.1, u1], fun v => by simpa [u2] using mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (bx.2 v), fun v hv => by simp [hN.2.2 v hv, u3 v hv]⟩,
      (all φ h₁).1.lev bx.2 fun v => by simp [u2], fun r => ⟨?_, fun L a b => (nb.inv _ r t _ φ s₁ bx (nφ r) L a b).trans ?_, low.trans ?_⟩⟩,
    (all φ h₁).2.2 s₁, t, ht, ec, ⟨H.1.1, s₁, bx, (all φ h₁).1⟩, nφ⟩
  · have := prod_box bx S
    rw [ec, Finset.prod_inv_distrib, ← Finset.prod_congr rfl fun v _ => Real.exp_log (norm_pos_iff.2 (t.isUnit.map (pv v)).ne_zero), ← Real.exp_sum, ← Real.exp_neg] at this
    rw [L.mul, neg_add, Real.exp_add, L.fin u S u1 u3]
    simp only [u2]
    exact mul_le_mul (by linarith [abs_nonneg (C₃ * C₂ * C₁ 0 * C₁ b₁), abs_nonneg (C₄ r * C₁ (ρ r))]) (this.trans (le_self_pow₀ c1 (by omega))) (by positivity) (by positivity)
  · rw [ec, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c1 (by omega)) (by positivity)
  · refine (le_of_eq (b := C₃ * C₂ * C₁ 0 * C₁ b₁ * analyticConductor S a l 0 ^ b₃ * ‖co 1 0 φ 1‖) (by ring)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_mul ((le_abs_self _).trans (by linarith [abs_nonneg (C₄ r * C₁ (ρ r))])) (pow_le_pow_right₀ c1 (by omega)) (by positivity) (by positivity)

end GeneralLinearForms.Growth.WhittakerTestVectors
