import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SphericalHeckeAlgebra.Generators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
variable {ϖ : (v.adicCompletion k)ˣ} {w0 : ℕ → GL (Fin n) (v.adicCompletion k) →₀ ℂ}

theorem isHeckeAlgebra_of_balancedGeneratorWeights (S : BalancedGeneratorWeights ϖ w0) : IsHeckeRealisation₂ v ϖ (hh (dat S) (dl n) (hadj S)) := by
  have h1 : ∀ F (θ : GL (Fin n) (v.adicCompletion k) → ℂ) (hθ : IsRightSpherical v θ), act (hh (dat S) (dl n) (hadj S) F) θ = (PolynomialOperator (dat S) F ⟨θ, hθ⟩).1 :=
    fun F θ hθ => hh1 (dat S) (dl n) (hadj S) F ⟨θ, hθ⟩
  refine ⟨fun F θ hθ => ?_, fun F F' θ hθ => ?_, fun c F F' θ hθ => ?_, fun θ hθ => ?_, fun j hj θ hθ => ?_, fun θ hθ => ?_, fun F θ hθ => ?_, fun F θ hθ => ?_⟩
  · rw [h1 F θ hθ]; exact (PolynomialOperator (dat S) F ⟨θ, hθ⟩).2
  · rw [h1 _ θ hθ, h1 F' θ hθ, h1 F _ (PolynomialOperator (dat S) F' ⟨θ, hθ⟩).2, Op_mul]; rfl
  · rw [h1 _ θ hθ, h1 F θ hθ, h1 F' θ hθ, Op_add, MvPolynomial.smul_eq_C_mul, Op_mul, Op_C, ← Algebra.smul_def]; rfl
  · rw [h1 _ θ hθ, ← MvPolynomial.C_1, Op_C, map_one]; rfl
  · rw [h1 _ θ hθ, Op_X, Wo_val_eq_act, act_ww_eq_cn_smul_Hs S (by omega) hθ, min_eq_left hj]; rfl
  · rw [h1 _ θ hθ, Op_X, Wo_val_eq_act, act_ww_succ_eq_translate_dia_inv]
  · rw [h1 _ θ hθ, ← du (dat S) (dl n) (DD S.C) (DD_square_formula S.C) (hg S) F]
    funext g
    exact congrFun (h1 F (θ ∘ transposeInverse₃) (DD S.C ⟨θ, hθ⟩).2) (transposeInverse₃ g)
  · rw [h1 _ θ hθ]; exact hh2 (dat S) (dl n) (hadj S) F ⟨θ, hθ⟩

theorem main : AdelicAnalysis.St_bas → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → DoubleCosetWeightSums → SymmetricFunctions.St_cos → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LocalZetaFunction.LevelIffLocalLevel → ExistsHeckeRealisation := by
  intro _ hcm hd hcos hc _ _ _ _ _ _ _ _ k _ _ v n ϖ hϖ
  have : ∀ j, ∃ w, j ≤ n → IsLeftBalanced (KO v n) (blockScalarDiagonal j ϖ) w ∧ IsRightBalanced (KO v n) (blockScalarDiagonal j ϖ) w := by
    intro j
    by_cases hj : j ≤ n
    · obtain ⟨w, hw⟩ := ex_w hd hcos (hc k n) hϖ hj
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose w0 hw0 using this
  exact ⟨_, isHeckeAlgebra_of_balancedGeneratorWeights (⟨hc k n, hcm, hd, hcos, hϖ, hw0⟩ : BalancedGeneratorWeights ϖ w0)⟩

end GeneralLinearForms.Proofs₂.SphericalHeckeTranslates
