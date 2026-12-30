import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.InducedVectors
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.TorusPointOfList

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningSphericalImage
open GeneralLinearForms GeneralLinearForms.SphericalVectors GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining GeneralLinearForms.Proofs₂.TorusPointOfList

theorem split {n : ℕ} (β : Fin n → ℂ) (a b : Fin n) (h : a.val + 1 = b.val) :
    ∃ A C : List ℂ, A.length = a.val ∧ List.ofFn β = A ++ β a :: β b :: C := by
  refine ⟨(List.ofFn β).take a.val, (List.ofFn β).drop (a.val + 2), ?_, ?_⟩
  · simp [a.isLt.le]
  · have ha : a.val < (List.ofFn β).length := by simp
    have hb : a.val + 1 < (List.ofFn β).length := by simp [h]
    conv_lhs => rw [← List.take_append_drop a.val (List.ofFn β)]
    rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb]
    have hbn := b.isLt
    simp [h]
    omega

theorem parameterList_ofFn {n : ℕ} (β : Fin n → ℂ) : tb (n := n) (List.ofFn β) = β := by
  funext j
  simp [tb, List.getD_eq_getElem?_getD]

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → LocalIntertwining.IntertwinerMapsPrincipalSeries → St_S → IntertwinerSphericalValueAtOne → IntertwinerSphericalVector := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hNi hS hN1 k _ _ v n μ _ hμ β hβ a b hab
  obtain ⟨A, C, hA, hL⟩ := split β a b hab
  obtain ⟨hFy, _, hU⟩ := hS k v n
  have hlen : (A ++ β a :: β b :: C).length = n := by rw [← hL]; simp
  have h0 : (0 : ℂ) ∉ A ++ β a :: β b :: C := by
    rw [← hL]; intro h
    obtain ⟨i, hi⟩ := (List.mem_ofFn' _ _).1 h
    exact hβ i hi
  have hI : IsInducedOfLevel v (A ++ β a :: β b :: C) 1 (Sph v β) := hL ▸ hFy.1 β hβ
  have h1 := (hNi k v n μ A C (β a) (β b) 1 (Sph v β) hμ hlen h0 one_ne_zero hI).1
  have hsw : β ∘ Equiv.swap a b = tb (n := n) (A ++ β b :: β a :: C) := by
    have := torusPointOfList_comp_swap (n := n) A C (β b) (β a) (ia := a) (ib := b) hA.symm (by rw [hA, hab])
    rw [← hL, parameterList_ofFn] at this
    exact this
  have hlen' : (A ++ β b :: β a :: C).length = n := by rw [← hlen]; simp
  have hL' : List.ofFn (β ∘ Equiv.swap a b) = A ++ β b :: β a :: C := by rw [hsw, ofFn_torusPointOfList hlen']
  have hβ' : β ∘ Equiv.swap a b ∈ Tor n := fun i => hβ _
  rw [← hL', hA] at h1
  rw [hU _ hβ' _ h1, hN1 k v n μ hμ β hβ a b hab]

end GeneralLinearForms.Proofs₂.IntertwiningSphericalImage
