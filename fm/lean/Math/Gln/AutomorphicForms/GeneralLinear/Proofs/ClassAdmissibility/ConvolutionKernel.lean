import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.Admissibility

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ClassConvolutionKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ClassAdmissibilityAction

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ReductionTheory.ReductionTheoryDef5 → ReductionTheory.St_right → KernelsHeckeCharacters.St_ker → ExistsCommutingConvolutionKernel := by
  intro _ hc _ _ _ _ _ _ _ _ _ _ ker k _ _ _ _ m U hU
  have C := hc k m
  obtain ⟨M, α, hM, hK, hs⟩ := ker k m U hU
  refine ⟨M, α, hM, hK, hs, fun ν F hν cF LF LνF => ?_⟩
  have form : ∀ F : G k m → ℂ, Lev Set.univ M F → ∀ g, cv α F g = ∫ y, (α y : ℂ) * F (g * jE (glInfiniteComponent y)) ∂Measure.haar := fun F LF g => by
    unfold cv
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    by_cases h : α y = 0
    · rw [h]; simp
    · have := LF _ (g * jE (glInfiniteComponent y)) (hK.fin y h)
      rw [← this]
      congr 2
      group
  have comm : ∀ (u : GL (Fin m) (EE k)) h, glInfiniteComponent h = 1 → (jE u : G k m) * h = h * jE u := fun u h hh => by
    refine C.ext _ _ (by rw [map_mul, map_mul, hh, one_mul, mul_one]) fun v => ?_
    rw [map_mul, map_mul, (C.jE u).2 v, one_mul, mul_one]
  have int : ∀ g, Integrable (fun y => (α y : ℂ) * F (g * jE (glInfiniteComponent y))) (Measure.haar : Measure (G k m)) := fun g => by
    refine Continuous.integrable_of_hasCompactSupport ((Complex.continuous_ofReal.comp hK.cont).mul (cF.comp (continuous_const.mul (C.cont.2.1.comp C.cont.1)))) ?_
    refine HasCompactSupport.mul_right ?_
    exact hK.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  funext g
  rw [form _ LνF]
  unfold act Finsupp.sum
  simp only [Finset.mul_sum]
  rw [integral_finset_sum _ fun h hh => by
    have := (int (g * h)).const_mul (ν h)
    refine this.congr (.of_forall fun y => ?_)
    beta_reduce
    have e : g * h * jE (glInfiniteComponent y) = g * jE (glInfiniteComponent y) * h := by rw [mul_assoc, ← comm _ h (hν h hh), mul_assoc]
    rw [e]; ring]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [form F LF, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  beta_reduce
  have e : g * h * jE (glInfiniteComponent y) = g * jE (glInfiniteComponent y) * h := by rw [mul_assoc, ← comm _ h (hν h hh), mul_assoc]
  rw [e]; ring

end GeneralLinearForms.Proofs₂.ClassConvolutionKernel
