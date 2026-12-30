import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.CoefficientConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.Continuity
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalZetaCharacterScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.FourierCoefficientInvariance₂ GeneralLinearForms.Proofs₂.FourierCoefficientConjugation

theorem kernelContinuity_aux (hψ' : AdelicAnalysis.St_psi) (ha : AdelicAnalysis.St_avg) (hm : ReductionTheory.St_mat) (co1 : MirabolicExpansion.St_co1) (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (c : kˣ)
    (φ : G k n → ℂ) (hc : Continuous φ) (hφ : IsInvariantRationalUnipotentFromRow n φ) : ∀ p g, co c.val p φ g = co 1 p φ (rat (dc n c) * g) := by
  have coC := GeneralLinearForms.Proofs₂.FourierCoefficientContinuity.main hψ' ha hm co1
  have hψ := ps_of hψ' k
  have Cc := co1 k n c.val
  have C1 := co1 k n 1
  have key : ∀ t p, n - 1 - p = t → ∀ g, co c.val p φ g = co 1 p φ (rat (dc n c) * g) := fun t => by
    induction t with
    | zero =>
      intro p hp g
      rw [Cc.top p _ (by omega), C1.top p _ (by omega)]
      exact (hφ _ g ((hm k n).z0 _).2.2.2.2.1).symm
    | succ t ih =>
      intro p hp g
      have h0 : 0 < p + 1 := by omega
      have hn : p + 1 < n := by omega
      have sc := Cc.step (p + 1) φ h0 hn
      have s1 := C1.step (p + 1) φ h0 hn
      rw [Nat.add_sub_cancel] at sc s1
      rw [sc, s1, step_eq hm 1]
      have cF : Continuous (co 1 (p + 1) φ) := (coC k n 1 φ n hc hφ (p + 1) hn.le).1
      have iF := (coC k n 1 φ n hc hφ (p + 1) hn.le).2.1
      rw [← lin' ha _ (H_cont hψ 1 (p + 1) cF _ _) (H_per hψ hm 1 (p + 1) iF _ _) _ (dg fun i : Fin (p + 1) => c ^ (p + 1 - i.val))]
      unfold step
      congr 1
      funext x
      have mv : ((dg fun i : Fin (p + 1) => c ^ (p + 1 - i.val)).val.map (algebraMap k (Ad k))) *ᵥ x = fun i => algebraMap k (Ad k) ((c ^ (p + 1 - i.val) : kˣ) : k) * x i := by
        show ((Matrix.diagonal fun i : Fin (p + 1) => ((c ^ (p + 1 - i.val) : kˣ) : k)).map (algebraMap k (Ad k))) *ᵥ x = _
        rw [Matrix.diagonal_map (map_zero _)]
        funext i
        rw [Matrix.mulVec_diagonal]
      unfold H
      rw [mv, ← last_eq_lastRow_one_dotProduct hm, ih (p + 1) (by omega), ← mul_assoc, conj_col c hn, mul_assoc, map_one, one_mul]
      congr 3
      unfold lastEntry
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · beta_reduce
        rw [(by omega : p + 1 - a.val = 1), pow_one]
      · simp
  exact fun p g => key _ p rfl g

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → FactorizationUnderCharacterScaling := by
  intro _ hψ ha hm co1 _ _ _ _ _ _ _ _ _ _ _ _ _ k _ _ _ v n c φ w κ c0 hc hφ hF
  have e := kernelContinuity_aux hψ ha hm co1 k n (Units.mk0 c c0) φ hc hφ 0
  refine ⟨fun x => w (gv v (rat (dc n (Units.mk0 c c0))) * x), fun h => κ (rat (dc n (Units.mk0 c c0)) * h), fun h => ?_, fun x h => ?_⟩
  · have := e h
    rw [Units.val_mk0] at this
    rw [this, hF.1, map_mul]
  · beta_reduce
    rw [← mul_assoc, hF.2]

end GeneralLinearForms.Proofs₂.LocalZetaCharacterScaling
