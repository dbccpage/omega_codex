import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceNormality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrenceZetaLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → RaySeriesSumClosure → ZetaIntegralFiniteDecomposition → ZetaIntegralUnipotentReduction → TorusIntegralRaySeries → LocalZetaIntegralRaySeries := by
  intro hb hc rsA zK zN zT k _ _ v μ _ n ϖ t hn hϖ ht Ψ hΨ
  obtain ⟨N, κ, Θ, hκ, hZ⟩ := zK k v μ n t ht Ψ hΨ
  obtain ⟨r0, radd, -, rtr, rcong⟩ := rsA k v n ϖ t
  choose θ hθ hJ using fun i => zN k v μ n t (Θ i) ht (hκ i).2.1 (hκ i).2.2
  have one : ∀ i, IsFiniteSumOfRaySeries v ϖ t fun Λ s => TorusZetaIntegral μ (θ i) (fun g => Λ (g * κ i)) s := fun i => rtr _ (κ i) (hκ i).1 (zT k v μ n ϖ t (θ i) hn hϖ ht (hθ i))
  have all : ∀ T : Finset (Fin N), IsFiniteSumOfRaySeries v ϖ t fun Λ s => ∑ i ∈ T, TorusZetaIntegral μ (θ i) (fun g => Λ (g * κ i)) s := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using r0
    | insert i T hi ih =>
      simp only [Finset.sum_insert hi]
      exact radd _ _ (one i) ih
  refine rcong _ _ (((n : ℝ) + 1) / 2) (fun Λ hW hL s hs => ?_) (all Finset.univ)
  rw [hZ Λ hW.2 hL s hs.le]
  exact Finset.sum_congr rfl fun i _ => hJ i _ (wt_tr hW) (congruence_invariant_translate (hb k) (hc k n) (hκ i).1 hL) s hs.le

end GeneralLinearForms.Proofs₂.RecurrenceZetaLemma
