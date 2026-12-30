import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Characters.ProductDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriUnramifiedCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.CuspFormsOnGL1
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (near_one near_mul)

variable {k : Type} [Field k] [NumberField k]

theorem near_pow {n : ℕ} (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ 0 M y) (m : ℕ) : Near Set.univ 0 M (y ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact near_one _ _
  | succ m ih => rw [pow_succ']; exact near_mul C h ih

theorem lev {n : ℕ} (C : AdelicGLComponentProperties k n) (θ : (Ad k)ˣ →* ℂ) (hθ : IsChar θ) :
    ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M fun g : G k n => θ (GeneralLinearGroup.det g) := by
  have hU : {y : G k n | ‖θ (GeneralLinearGroup.det y) - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k n) := by
    refine (isOpen_lt (((hθ.cont.comp Matrix.GeneralLinearGroup.continuous_det).sub continuous_const).norm) continuous_const).mem_nhds ?_
    simp
  obtain ⟨ε, M, hε, hM, hN⟩ := C.nhd' _ hU
  refine ⟨M, hM, fun y g hy => ?_⟩
  have h1 : θ (GeneralLinearGroup.det y) = 1 := by
    refine no_small fun m => ?_
    have hm := near_pow C hy m
    have := hN (y ^ m) ⟨hm.1.trans hε.le, hm.2⟩
    rw [← map_pow, ← map_pow]
    exact le_of_lt this
  show θ (GeneralLinearGroup.det (g * y)) = θ (GeneralLinearGroup.det g)
  rw [map_mul, map_mul, h1, mul_one]

theorem unr (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k 1) (θ : (Ad k)ˣ →* ℂ) (hθ : IsChar θ) : ∀ᶠ u in cofinite, ∃ e, IsUnramifiedWithValueAt θ u e ∧ ‖e‖ = 1 := by
  obtain ⟨F, hF⟩ := GeneralLinearForms.Proofs₂.CharacterProductDecomposition.sub Bs C θ hθ
  rw [Filter.eventually_cofinite]
  refine F.finite_toSet.subset fun u hu => ?_
  by_contra huF
  refine hu ?_
  have un : ∀ t : (u.adicCompletion k)ˣ, Valued.v t.val = 1 → cu θ u t = 1 := fun t ht => by
    refine hF _ (C.jF u _).1 (fun v hv => (C.jF u _).2.2 v fun h => huF (h ▸ hv)) fun v => ?_
    by_cases e : v = u
    · subst e
      rw [(C.jF v _).2.1]; exact blockScalar_mem_integralGL Bs C ht
    · rw [(C.jF u _).2.2 v e]; exact one_mem _
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  refine ⟨cu θ u ϖ, fun t j ht => ?_, hθ.abs _⟩
  have hw : Valued.v ((ϖ ^ j)⁻¹ * t).val = 1 := by
    rw [Units.val_mul, map_mul, ht, Units.val_inv_eq_inv_val, map_inv₀, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    simp
  show cu θ u t = cu θ u ϖ ^ j
  rw [show t = ϖ ^ j * ((ϖ ^ j)⁻¹ * t) by rw [mul_inv_cancel_left], localCharacter_mul₅, un _ hw, mul_one, cu_zpow_eq_zpow]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → HeckeCharacterAlmostUnramified := by
  intro _ _ _ hb hc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ θ hθ
  exact ⟨unr (hb k) (hc k 1) θ hθ, fun n => lev (hc k n) θ hθ⟩

end GeneralLinearForms.Proofs₂.IwahoriUnramifiedCharacter
