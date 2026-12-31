import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GodementJacquet.DualIntegral
import Gln.AutomorphicForms.GeneralLinear.StandardFunctionalEquation.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelLeftZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral GeneralLinearForms.Proofs₂.GodementJacquetLeftSide

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def ScaledLevelIndicator (M : (Ad k)ˣ) (r : Pl k → ℂ) : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ := fun u x => r u * IK u (pv u M.val) x

theorem H0_eq' (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (r : Pl k → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (y : G k n) :
    GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b' y = b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * ∏ u ∈ S, r u * if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0 := by
  unfold GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  have harg : (fun i j => ((1 : (u.adicCompletion k)ˣ)).val * (gv u y).val j i : Mx n (u.adicCompletion k)) = fun i j => (gv u y).val j i := by
    funext i j; simp
  rw [harg]
  show r u * IK u _ (fun i j => (gv u y).val j i) = _
  rw [congruenceIndicator_transpose Bs C u _ (hM u hu)]

theorem set_eq' (Bs : AdeleComponentProperties k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∉ S, ‖pv u M.val‖ = 1) :
    (IntegralAwayFrom S ∩ AvV S n M : Set (G k n)) = CongruenceSetAwayFrom n ∅ M := by
  ext y
  constructor
  · rintro ⟨h2, h3⟩ u _
    by_cases hu : u ∈ S
    · exact h3 u hu
    · exact mem_congruenceSubgroup_of_norm_eq_one₂ Bs u _ (hM u hu) _ (h2 u hu)
  · intro h
    exact ⟨fun u _ => (h u (by simp)).1, fun u _ => h u (by simp)⟩

variable [AdeleTopologyProperties k]

theorem step4 (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : ∀ u ∈ S, ‖pv u M.val‖ < 1) (hMP : ∀ u ∉ S, ‖pv u M.val‖ = 1)
    (μ : ∀ u : Pl k, Measure (u.adicCompletion k)) (r : Pl k → ℂ) (b' : (Fin (n * n) → EE k) → ℂ) (φ : G k n → ℂ) (w : ℂ) :
    ∫ y in IntegralAwayFrom S, GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b' y * (conj (TranslatedInnerProduct φ φ y) * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det y)) * exp (w * lnd y) ∂Measure.haar
      = (∏ u ∈ S, r u) * LocalZetaFunction.B0 ∅ M μ b' φ w := by
  have pw : ∀ y : G k n, GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral.H0 S (ScaledLevelIndicator M r) (fun _ => 1) b' y * (conj (TranslatedInnerProduct φ φ y) * (1 : (Ad k)ˣ →* ℂ) (GeneralLinearGroup.det y)) * exp (w * lnd y) =
      (AvV S n M).indicator (fun y => (∏ u ∈ S, r u) * ((∏ u ∈ (∅ : Finset (Pl k)), LocalMatrixFourierTransform₂ u (μ u) (IK u (pv u M.val)) (gv u y).valᵀ) * b' (MatrixZetaIntegrals.vec (glInfiniteComponent y).valᵀ) * conj (TranslatedInnerProduct φ φ y) * exp (w * lnd y))) y := by
    intro y
    rw [H0_eq' Bs C S M hM r b' y]
    by_cases hA : y ∈ AvV S n M
    · rw [Set.indicator_of_mem hA, Finset.prod_congr rfl (fun u hu => by rw [if_pos (hA u hu), mul_one] : ∀ u ∈ S, (r u * if gv u y ∈ PrincipalCongruenceSubgroup₉ u n (pv u M.val) then 1 else 0) = r u),
        Finset.prod_empty, MonoidHom.one_apply]
      ring
    · rw [Set.indicator_of_notMem hA]
      obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S, gv u y ∉ PrincipalCongruenceSubgroup₉ u n (pv u M.val) := by
        by_contra hh; push Not at hh; exact hA hh
      rw [Finset.prod_eq_zero hu (by rw [if_neg hu', mul_zero])]
      ring
  simp only [pw]
  rw [setIntegral_indicator (AvV_meas Bs C S M), set_eq' Bs S M hMP, integral_const_mul]
  rfl

end GeneralLinearForms.Proofs₂.LevelLeftZetaIntegral
