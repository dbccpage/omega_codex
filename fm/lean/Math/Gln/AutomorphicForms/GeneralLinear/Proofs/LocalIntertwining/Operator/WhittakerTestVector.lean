import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.WhittakerFunctionalVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningWhittakerTestVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.Proofs₂.LocalZetaTorusCharacter (torusChar_multiplicative torusChar_trivial_on_congruence e0Spec)
open GeneralLinearForms.Proofs₂.LocalInducedModel (smallT)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem exists_induced_vector_whittaker_one_ne_zero (bas : AdelicAnalysis.St_bas) (q1 : NumberFieldPlaces.St_q1) (nrE : LocalZetaFunction.UnipotentSubgroupsCompact) (e0 : LocalZetaFunction.St_e0) (wb1 : LocalZetaFunction.WhittakerValueAtOneNonzero) (psk : GammaMultiplicativity.AdditiveCharacterTrivialNearZero) {c : k} (hc : c ≠ 0) (L : List ℂ) (h0 : (0 : ℂ) ∉ L) :
    ∃ (t : v.adicCompletion k) (F : GL (Fin L.length) (v.adicCompletion k) → ℂ), t ≠ 0 ∧ IsInducedOfLevel v L t F ∧ PrincipalSeriesWhittakerFunction v c F 1 ≠ 0 := by
  obtain ⟨t0, ht0, _, hpsi⟩ := psk k v c
  obtain ⟨t₁, h1, h2, h3⟩ := smallT bas q1 v ‖t0‖ (norm_pos_iff.2 ht0)
  let ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ := fun _ => 1
  have hξ : IsTrivialOnOneUnits v t₁ (fun i t => ξ i t) := fun _ _ _ => rfl
  have hχ : chX v ξ L = IwahoriForms.chU v L := by
    funext i t; simp [chX, ξ]
  have hofn : List.ofFn L.get = L := List.ofFn_get L
  have hS := e0Spec (n := L.length) nrE e0 v t₁ h1 h2 (chX v ξ L) (torusChar_multiplicative v ξ L h0) (torusChar_trivial_on_congruence bas v ξ L t₁ h2 hξ)
  obtain ⟨⟨U, _, hCT⟩, hLj⟩ := hS
  have hW := wb1 k v L.length c t₁ ξ hc h1 h2 hξ (fun x hx => hpsi x (hx.trans h3)) L.get (fun i h => h0 (h ▸ List.get_mem L i))
  refine ⟨t₁, E0 v t₁ (chX v ξ L), h1, ⟨hχ ▸ hCT.ind, hLj⟩, ?_⟩
  unfold Wbt at hW
  rw [hofn] at hW
  exact hW

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → LocalZetaFunction.TwistedUnipotentMeanFiniteSum → LocalZetaFunction.TwistedMeanSupport → LocalZetaFunction.WhittakerFunctionalExists → LocalZetaFunction.WhittakerFunctionalUniqueLinear → LocalZetaFunction.St_e0 → LocalZetaFunction.CellVectorWhittakerLaurent → LocalZetaFunction.WhittakerValueAtOneNonzero → GammaMultiplicativity.AdditiveCharacterTrivialNearZero → LocalIntertwining.St_Nu := by
  intro bas _ _ lcF _ _ _ _ q1 _ _ _ nu nrE _ wl _ _ nuF _ lamE _ e0 _ wb1 psk k _ _ v n c L Λ hc hL h0 hlin htyp
  subst hL
  obtain ⟨t₀, F₀, ht₀, hF₀, hW₀⟩ := exists_induced_vector_whittaker_one_ne_zero (v := v) bas q1 nrE e0 wb1 psk hc L h0
  refine ⟨Λ F₀ / PrincipalSeriesWhittakerFunction v c F₀ 1, fun t F ht hF => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := common t₀ t ht₀ ht
  have i0 := inducedLevel_of_norm_le h1 hF₀
  have i1 := inducedLevel_of_norm_le h2 hF
  obtain ⟨iG, hWG⟩ := (wl k v _ c L s F₀ hc hs i0).2.2.2.2.2.1 F (-(PrincipalSeriesWhittakerFunction v c F 1 / PrincipalSeriesWhittakerFunction v c F₀ 1)) i1
  have hz : PrincipalSeriesWhittakerFunction v c (-(PrincipalSeriesWhittakerFunction v c F 1 / PrincipalSeriesWhittakerFunction v c F₀ 1) • F₀ + F) 1 = 0 := by
    rw [hWG]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have := kill lcF nu nrE wl nuF lamE hc Λ hlin htyp hs iG hz
  rw [hlin s F₀ F _ hs i0 i1] at this
  field_simp
  field_simp at this
  linear_combination this

end GeneralLinearForms.Proofs₂.IntertwiningWhittakerTestVector
