import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.TestFunctions.GlobalIntegralFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalIntegrals.OneSide

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (mv_vec congruenceIndicator_localMatrix)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → MatrixZetaIntegrals.St_mc → MatrixZetaIntegrals.St_eul → MatrixZetaIntegrals.TamagawaUnramifiedZeta → MatrixZetaIntegrals.St_arch → MatrixZetaIntegrals.St_A → ReductionTheory.St_vol → RankinSelbergIntegrals.St_log → GluedTestFunctionFourierTransform → AuxiliaryIntegralProperty → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → TwistsAndConjugates.UniformiserAndDetCompatibility → ReductionTheory.ReductionTheoryDef3 → LocalSphericalIntegrals.LocalHaarMeasureProperties → AuxiliaryTestIntegralValue := by
  intro hb hpsi hmc heul htam harch hA hvol hlog htfA hintg hc hq hlcF _ _ _ _ _ _ hln hp hom hmuv k _ _ _ v n S T D M N a χ e g φ σ₁ hn hAux hVec
  have Bs := hb k
  have C := hc k n
  have hMc := hmc k n S M g φ hn hVec
  have hD := hAux.dp.1
  have hNT : ∀ u ∉ T, ‖pv u N.val‖ = 1 := fun u hu => hD.md.2.2 u (by simpa using hu)
  have hMS : ∀ u ∉ S, ‖pv u M.val‖ = 1 := fun u hu => hAux.md.1.2.2 u (by simpa using hu)
  have nrm : ∀ u, ‖pv u (M * N).val‖ = ‖pv u M.val‖ * ‖pv u N.val‖ := fun u => by rw [Units.val_mul, map_mul, norm_mul]
  have hM1 : ∀ u, ‖pv u M.val‖ ≤ 1 := hAux.md.1.2.1
  have hN1 : ∀ u, ‖pv u N.val‖ ≤ 1 := hD.md.2.1
  have hNoff : ∀ u ∉ S ∪ T, ‖pv u (M * N).val‖ = 1 := fun u hu => by
    rw [Finset.mem_union, not_or] at hu
    rw [nrm, hMS u hu.1, hNT u hu.2, one_mul]
  have haT : ∀ u ∉ T, ‖pv u a.val‖ = 1 := fun u hu => by
    have := hD.nm.2 u
    rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, norm_mul, norm_pow, hNT u hu, one_pow, mul_one] at this
  have hS : ∀ u ∈ S ∪ T, ‖pv u (M * N).val‖ < 1 := fun u hu => by
    rw [nrm]
    rcases Finset.mem_union.1 hu with h | h
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hN1 u)).trans_lt (hAux.md.2 u h)
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hM1 u)).trans_lt (hAux.dp.2 u h)
  have hI : IsIntegralAdele₂ (M * N).val := fun u => by rw [nrm]; exact mul_le_one₀ (hM1 u) (norm_nonneg _) (hN1 u)
  have hle : ∀ u, ‖pv u (M * N).val‖ ≤ ‖pv u M.val‖ := fun u => by rw [nrm]; exact mul_le_of_le_one_right (norm_nonneg _) (hN1 u)
  have hleN : ∀ u, ‖pv u (M * N).val‖ ≤ ‖pv u N.val‖ := fun u => by rw [nrm]; exact mul_le_of_le_one_left (norm_nonneg _) (hM1 u)
  have vT : v ∉ T := Finset.disjoint_left.1 hAux.mem.2.1 hAux.mem.1
  have hv : ‖pv v (M * N).val‖ = ‖pv v M.val‖ := by rw [nrm, hNT v vT, mul_one]
  have hMv := hAux.md.2 v hAux.mem.1
  have mdU : IsModulus₂ Set.univ (M * N) := ⟨by rw [Units.val_mul, map_mul, hAux.md.1.1, hD.md.1, one_mul], hI, fun u hu => absurd (Set.mem_univ u) hu⟩
  obtain ⟨κ₀, hκ₀, harch'⟩ := harch k n
  obtain ⟨c, A, hc0, hvol'⟩ := hvol k n
  obtain ⟨hmeas, hlow, _⟩ := hvol' (1 / 2) (M * N) (by norm_num) le_rfl mdU
  have hfin := near_fin C (hom k n) (M * N)
  have hVpos : 0 < ((Measure.haar : Measure (G k n)) {y : G k n | Near Set.univ (1 / 2) (M * N) y}).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) hlow).ne' hfin.ne
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = max σ₁ ((n : ℝ) * n + 3) + 1 := ⟨_, rfl⟩
  have hσ1 : σ₁ < σ := by rw [hσ]; linarith [le_max_left σ₁ ((n : ℝ) * n + 3)]
  have hσ2 : (n : ℝ) * n + 3 < σ := by rw [hσ]; linarith [le_max_right σ₁ ((n : ℝ) * n + 3)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ3 : 3 < σ := by nlinarith
  have hw : ((σ : ℂ) + ((n : ℂ) - 1) / 2) = ((σ + ((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  obtain ⟨ε, b, hB, hAf⟩ := hA k n (TranslatedInnerProduct φ φ) ‖((σ : ℂ) + ((n : ℂ) - 1) / 2)‖ hMc.bc hMc.one
  have hA0 := ((hAf _ fun s => rfl).2 ((σ : ℂ) + ((n : ℂ) - 1) / 2) le_rfl)
  refine ⟨ε, b, hB, (σ : ℂ), by simpa using hσ1, ?_⟩
  have : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  obtain ⟨μ, hμ⟩ := (hlcF k v).2.1
  obtain ⟨Θ', -, -, -, hΨ⟩ := htfA k v n S T D M N a χ e ε b μ hAux hB
  obtain ⟨cE, -, -, hmaj⟩ := hΨ (IK v (pv v M.val)) (IK_mem_TsF _ (idele_component_ne_zero₂ M v))
  obtain ⟨P₀, hP₀⟩ := hintg k n (σ + ((n : ℝ) - 1) / 2) (by linarith)
  obtain ⟨C₀, c₀, hC₀⟩ := hmaj P₀
  obtain ⟨Cf, hCf⟩ := hMc.bc.2
  have F1e : ∀ y : G k n, F1 (M * N) a χ b (TranslatedInnerProduct φ φ) y = gluing₂ v (IK v (pv v M.val)) (ThV v T (M * N) a b) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) := fun y => by
    rw [F1, glu_IK_ThV_eq_Ph Bs hpsi T M (M * N) a haT hI hv hMv]
  have cvec : Continuous fun y : G k n => (MatrixZetaIntegrals.vec y.val : Fin (n * n) → Ad k) := continuous_pi fun i => Units.continuous_val.matrix_elem _ _
  have hint : Integrable (fun y : G k n => F1 (M * N) a χ b (TranslatedInnerProduct φ φ) y * exp (((σ : ℂ) + ((n : ℂ) - 1) / 2) * lnd y)) Measure.haar := by
    rw [hw]
    refine hP₀ (C₀ * Cf) c₀ _ ?_ fun y => ?_
    · rw [show F1 (M * N) a χ b (TranslatedInnerProduct φ φ) = fun y : G k n => gluing₂ v (IK v (pv v M.val)) (ThV v T (M * N) a b) (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) from funext F1e]
      exact ((cE.comp cvec).mul (hMc.bc.1.mul (hD.ch.cont.comp GeneralLinearForms.Proofs₂.LocalIntegralOneSide.det_cont))).measurable
    · rw [F1e, norm_mul, norm_mul, hD.ch.abs, mul_one, mul_right_comm]
      exact mul_le_mul (hC₀ _).1 (hCf y) (norm_nonneg _) ((norm_nonneg _).trans (hC₀ (MatrixZetaIntegrals.vec y.val)).1)
  have hloc : ∀ u ∉ S ∪ T, IsUnramifiedWithValueAt χ u (e u) ∧ (g u).card = n ∧ (g u).prod ≠ 0 ∧ ∀ z ∈ g u, ‖z‖ ≤ q u := fun u hu => by
    rw [Finset.mem_union, not_or] at hu
    exact ⟨(hAux.un u hu.2).1, (hVec.loc u hu.1).1.1, (hVec.loc u hu.1).2.1, (hVec.loc u hu.1).2.2⟩
  have hsum := (hlog k (S ∪ T) (tw g e)).1 n 1 3 (fun u hu => by
    have hu' := hu
    rw [Finset.mem_union, not_or] at hu'
    refine ⟨by rw [tw, Multiset.card_map, (hloc u hu).2.1], fun z hz => ?_⟩
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, (hAux.un u hu'.2).2, mul_one, Real.rpow_one]
    exact (hloc u hu).2.2.2 z' hz') (by norm_num)
  have hL := ((hlog k (S ∪ T) (tw g e)).2 3 hsum).2.2 (σ : ℂ) (by simpa using hσ3)
  have e0 : ∫ y in CongruenceSetAt v n (pv v M.val), ThV v T (M * N) a b (MatrixZetaIntegrals.vec y.val) * (TranslatedInnerProduct φ φ y * χ (GeneralLinearGroup.det y)) * exp (((σ : ℂ) + ((n : ℂ) - 1) / 2) * lnd y) ∂Measure.haar =
      ∫ y, F1 (M * N) a χ b (TranslatedInnerProduct φ φ) y * exp (((σ : ℂ) + ((n : ℂ) - 1) / 2) * lnd y) ∂Measure.haar := by
    rw [← integral_indicator (GeneralLinearForms.Proofs₂.LocalIntegralOneSide.congruenceAtPlace_measurableSet C _)]
    congr 1
    funext y
    rw [F1e, gluing₂, mv_vec, congruenceIndicator_localMatrix Bs v _ hMv]
    by_cases hy : y ∈ CongruenceSetAt v n (pv v M.val)
    · rw [Set.indicator_of_mem hy, if_pos (show gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) from hy), one_mul]
    · rw [Set.indicator_of_notMem hy, if_neg (show ¬ gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) from hy)]; simp
  rw [e0, rtF hq hp hb hc hln hpsi hom hmuv htam heul κ₀ harch' hD hMc Finset.subset_union_left hloc hNoff
    (fun u hu => haT u fun h => hu (Finset.mem_union_right _ h)) hS hI hle hleN hmeas b (σ : ℂ) _ _ hB.1.continuous (by simpa using (by linarith : (1 : ℝ) < σ)) rfl hint hL]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hκ₀.ne') (ofReal_ne_zero.2 hVpos.ne')) hA0)

end GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
