import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalVectors.HeckeRelations
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.IwahoriEigenvectors.IwahoriSet

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnramifiedHeckeRelations
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.SphericalHeckeRelations

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem act_lc {H : Type} [Group H] (m : H →₀ ℂ) (F : H → ℂ) (g : H) :
    act m F g = Finsupp.linearCombination ℂ (fun x => F (g * x)) m := by
  unfold act
  rw [Finsupp.linearCombination_apply]
  rfl

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SymmetricFunctions.St_cos → SphericalVectors.St_S → SphericalVectors.St_heS → SphericalVectors.SatakeParametersOfInducedRelations := by
  intro hb hcm _ hc hS hH k _ _ v n β φ hβ H
  have hL := ((hS k v n).1.1 β hβ).2
  refine ⟨by simp, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · have := congrFun (H (Finsupp.single x 1 - Finsupp.single 1 1) (funext fun g => by
      rw [act_lc, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, mul_one, one_smul, one_smul]
      have := hL x (GeneralLinearForms.Proofs₂.LocalZetaIwahoriEigenvector.mem_congruenceSubgroup_one_of_mem_integralGL (hb k) (hcm k n) hx) g
      simp only [MonoidHom.id_apply] at this
      rw [this, sub_self]; rfl)) g
    rw [aJ_single_sub_single_one] at this
    exact sub_eq_zero.1 this
  · have hO := GeneralLinearForms.Proofs₂.PrimePowerHeckeOrbits.orb_fin hc k v n i ϖ hϖ hi
    have := congrFun (H ((∑ h ∈ hO.toFinset, Finsupp.single h.out 1) - Finsupp.single 1 (√(q v) ^ (i * (n - i)) * (Finset.univ.val.map β).esymm i)) (funext fun g => by
      rw [act_lc, map_sub, map_sum, Finsupp.linearCombination_single, mul_one, smul_eq_mul]
      simp only [Finsupp.linearCombination_single, one_smul]
      rw [← finsum_mem_eq_finite_toFinset_sum _ hO, hH k v n i ϖ hϖ hi β hβ g, sub_self]; rfl)) g
    rw [aJ_sum_single_sub_eq_hecke_sub] at this
    exact sub_eq_zero.1 this

end GeneralLinearForms.Proofs₂.UnramifiedHeckeRelations
