import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.TorusParameters
import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SphericalVectors
open GeneralLinearForms.Proofs₂.IntertwiningTorusParameters (split nz comp_perm_mem_torus)

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → LocalIntertwining.St_m1 → SphericalVectors.St_S → SphericalVectors.IntertwinerSphericalVector → SphericalVectors.IntertwinerUnramifiedCharacter → SphericalVectors.SphericalWhittakerFunctionalEquation := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwl _ _ hm1 hS hNS hNc k _ _ v n c hc β hβ a b hab
  obtain ⟨μ, hμ, hM⟩ := hm1 k v
  obtain ⟨A, C, hA, e1, -⟩ := split β a b hab
  have hI := (hS k v n).1.1 β hβ
  have hI' := (hS k v n).1.1 _ (comp_perm_mem_torus hβ (Equiv.swap a b))
  have h0 := nz hβ
  have hl : (List.ofFn β).length = n := List.length_ofFn
  have h1 := hNc k v n c μ hM hc A C (β a) (β b) 1 (Sph v β) (e1 ▸ hl) (e1 ▸ h0) one_ne_zero (e1 ▸ hI) 1
  rw [hA, hNS k v n μ hM β hβ a b hab] at h1
  have h2 := ((hwl k v n c _ 1 _ hc.1 one_ne_zero hI').2.2.2.2.2.1 _ ((1 - β a / ((q v : ℂ) * β b)) - 1) hI').2
  have e : ((1 - β a / ((q v : ℂ) * β b)) - 1) • Sph v (β ∘ Equiv.swap a b) + Sph v (β ∘ Equiv.swap a b)
      = (1 - β a / ((q v : ℂ) * β b)) • Sph v (β ∘ Equiv.swap a b) := by
    rw [sub_smul, one_smul, sub_add_cancel]
  rw [e] at h2
  rw [h2] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  unfold SphericalVectors.SphericalWhittakerValue
  rw [← h1]; ring

end GeneralLinearForms.Proofs₂.IntertwiningFunctionalEquation
