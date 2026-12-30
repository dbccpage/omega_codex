import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
open GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue (tower_of_cuspidal isChar_one characterAt_one₂ diagonal_unit_one_of_commRing base_one)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem gauge (h : n ≤ m) {φ : AdelicBoundedContinuous k (m + 1)} (i : IsInvariantRationalUnipotentFromRow (m + 1) φ) (s : IsSmoothVector₃ φ) {M} (hM : IsIntegralAdele₂ M.val) (l : Lev Set.univ M φ) :
    ∃ M₀, ∀ N, ∃ K, ∀ p, Ga p N M₀ K fun g => co 1 p φ (up (h.trans m.le_succ) g) := by
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨M₀, H⟩ := TestFunctionGauge.norm_coefficient_le_prod_gauge s_RankinSelbergIntegrals_St_fmG (m + 1) 1 D (max (cR k n) ‖pinf (1 : Ad k)‖) one_ne_zero hD
  refine ⟨M₀ * M, fun N => ?_⟩
  obtain ⟨N', B, B0, H⟩ := H N
  refine ⟨B * (‖φ‖ + pN N' φ), fun p y t o hy ho => ?_⟩
  have Q := reductionTheory_matrix_holds (Ad k) (m + 1)
  simp only [map_mul, RankinSelbergPairLocalFactors.blockEmbedding_diagonal_eq_diagonal_pad]
  refine (H φ M p _ _ _ i s hM l ((Q.up _ _ y).2.2.1 0 (((reductionTheory_matrix_holds _ n).z0 y).2.1.1 hy)).1 (AdelicIwasawaDecomposition₅.blockEmbedding_mem_compactSet Q _ o ho)).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg B0 (add_nonneg (norm_nonneg _) (TestFunctionGauge.smoothSeminorm_nonneg _ _))))
  refine (TestFunctionGauge.prod_pad (h.trans m.le_succ) _ (fun i => p ≤ i ∧ i + 1 < m + 1) (fun _ => IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _)
    fun _ => TestFunctionGauge.gauge_gz_le_one _ _ _).trans_eq (Finset.prod_congr (Finset.filter_congr fun i _ => by omega) fun i _ => ?_)
  have := i.2
  simp [rt, show i.val < m by omega]
end RootExchange₄

open GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.PairIntegralUnequalRank (AA RestrictedProductIntegrand half_coefficients_cusp_upperBlock rel hasAllGauges_mul_of_norm_le co_le co_cont)
open GeneralLinearForms.Proofs₂.RankinSelbergUnfoldingValue (tower_of_cuspidal isChar_one characterAt_one₂ diagonal_unit_one_of_commRing)
theorem unfolding_eulerProduct_holds (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : UnfoldingEulerProduct k := by
  intro m n h S η η' α γ M M' φ φ' s hn un i1 i2 pr sm hM lv _ w1 w2 hs ne
  have h' := h.trans m.le_succ
  obtain ⟨M₀, ga⟩ := RootExchange₄.gauge h i1.1.1 sm hM.2.1 lv
  choose K ga using ga
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one k
  obtain ⟨X, hι, hc, -⟩ := trivial_extension_datum_exists k
  have xj : ∀ g : G k n, X.j h' g = up h' g := fun g => by
    show up h' (GeneralLinearGroup.map X.ι g) = _
    rw [hι]; rfl
  have T := tower_of_cuspidal reductionTheory_matrix_holds s_Rw_St_co3 s_Rw_St_towP s_Rw_St_half h' φ φ' i1.1 i2.1
  have bb : ∀ p g, ‖co (-1) p φ' g * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det g)‖ ≤ ‖φ'‖ := fun p g => by
    rw [norm_mul, isChar_one.abs, mul_one]; exact co_le s_Rw_St_co1 _ _ _ _
  have z0 : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → IsUnipotentTrivialColumns₂ (0 + 1) y := fun y hy => ((reductionTheory_matrix_holds _ n).z0 y).2.2.1.1 hy.1
  have up' := s_RankinSelbergIntegrals_unfoldingAlongTower k n _ _ s hn T (hasAllGauges_mul_of_norm_le (fun p _ N => ⟨M₀, K N, ga N p⟩) bb)
    (rel reductionTheory_matrix_holds s_Rw_St_co1 s_Rw_St_co4 (Nat.lt_succ_of_le h) hn φ φ' 1 i1.1 i2.1 isChar_one) hs
  obtain ⟨C, hC⟩ := s_RankinSelbergIntegrals_St_endI k n 0 0 M₀ K ‖φ'‖ hn le_rfl
  have int := (hC _ _ (fun N => ga N 0) (bb 0) (T.meas 0 hn) fun y g hy => by
    simp only [(half_coefficients_cusp_upperBlock s_Rw_St_half h' φ i1.1).unipotentEquivariant 0 hn y g (z0 y hy), norm_mul, (adelic_analysis_additive_character k).2.1, one_mul]).1 s (by simpa using hs)
  have b1 := un.2 D hD
  have loc := s_RankinSelbergIntegrals_St_LocP k n (m + 1) h' X η η' 1 S α γ 1 1 D (fun _ => 1) (fun g => co 1 0 φ (up h' g)) φ' hn hι hD
    (fun v _ g _ => ⟨φ, by rwa [L_c69.placesOver_self₂], fun ϖ l _ => by simp only [diagonal_unit_one_of_commRing, one_mul, xj, hc, map_mul, Nat.lt_succ_of_le h, or_true, if_true]⟩) i2
    (hc ▸ RankinSelbergUnfoldingValue.base_one _ _ _ b1) (RankinSelbergUnfoldingValue.base_one _ _ _ fun u hu => by rw [map_neg, map_neg, norm_neg]; exact b1 u hu)
    (fun u hu => ⟨characterAt_one₂ u, pr u hu⟩) (by simpa only [diagonal_unit_one_of_commRing, map_one] using w1) (by rwa [diagonal_unit_one_of_commRing])
  have E := s_RankinSelbergIntegrals_St_endE k n S 1 _ _ _ (s + (m + 1 - n) / 2) (T.meas 0 hn) (fun y g hy => T.invariantZ 0 hn y g (z0 y hy)) loc
  have e : s + (m + 1 - n) / 2 - ((((m + 1 : ℕ) : ℝ) - n) / 2 : ℝ) = s := by push_cast; ring
  have ml := (reduction_theory_aux_two k n).lnd.1.measurable
  simp only [e, diagonal_unit_one_of_commRing, one_mul, AA, RestrictedProductIntegrand, MonoidHom.one_apply, mul_one, ofReal_zero, sub_zero] at E up' int
  have sp := integral_add_compl (s := {g : G k n | lnd g < 0}) (measurableSet_lt ml measurable_const) int
  simp only [ig, (s_Rw_St_co1 k n (-1)).top n φ' n.le_succ, ← up', show {g : G k n | 0 ≤ lnd g} = {g : G k n | lnd g < 0}ᶜ by ext; simp, sp]
  exact E int ne

end GeneralLinearForms.Growth
