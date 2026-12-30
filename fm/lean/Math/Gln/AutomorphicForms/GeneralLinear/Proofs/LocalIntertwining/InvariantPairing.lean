import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CompactGroupMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalIntertwining

theorem getD_ne {L : List ℂ} (h0 : (0 : ℂ) ∉ L) (i : ℕ) : L.getD i 1 ≠ 0 := by
  by_cases h : i < L.length
  · rw [List.getD_eq_getElem _ _ h]
    exact fun e => h0 (e ▸ List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; exact one_ne_zero

theorem getD_map' (L : List ℂ) (i : ℕ) : (L.map fun z => (conj z)⁻¹).getD i 1 = (conj (L.getD i 1))⁻¹ := by
  have := List.getD_map (l := L) (n := i) (d := (1 : ℂ)) fun z : ℂ => (conj z)⁻¹
  simpa using this

theorem cov {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {L : List ℂ} (h0 : (0 : ℂ) ∉ L) {F E : GL (Fin n) (v.adicCompletion k) → ℂ}
    (hF : Ind (IwahoriForms.chU v L) F) (hE : Ind (IwahoriForms.chU v (L.map fun z => (conj z)⁻¹)) E) (y : GL (Fin n) (v.adicCompletion k)) (τ : Fin n → (v.adicCompletion k)ˣ) (g) (hy : Uni y) :
    F (y * dg τ * g) * conj (E (y * dg τ * g)) = ((dh τ ^ 2 : ℝ) : ℂ) * (F g * conj (E g)) := by
  rw [hF y τ g hy, hE y τ g hy, map_mul, map_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  unfold dh
  rw [← Finset.prod_pow]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm]
  unfold IwahoriForms.chU
  rw [getD_map', chi (getD_ne h0 _), one_mul, sq]

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → SymmetricFunctions.LocalIwasawaDecomposition₃ → TwistsAndConjugates.UniformiserAndDetCompatibility → GodementJacquet.St_inv → GodementJacquet.St_lc2 → PrincipalSeriesPairingInvariant := by
  intro _ _ _ hlcF hljC _ hc _ _ hlcF2 _ _ hnu _ _ _ _ _ _ _ hinv hlc2 k _ _ _ v n L t F E h0 ht hF hE x
  by_cases hV : ((Measure.haar : Measure (G k n)) (B0 k n)).toReal = 0
  · unfold mK; rw [hV]; simp
  have : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have : SecondCountableTopology (v.adicCompletion k) := secondCountable_of_proper
  have : SecondCountableTopology (GL (Fin n) (v.adicCompletion k)) :=
    haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (v.adicCompletion k)) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → _))
    haveI : SecondCountableTopology (Matrix (Fin n) (Fin n) (v.adicCompletion k))ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
    Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨μ, hμ⟩ := (hlcF k v).2.1
  have hL := hlcF2 k v μ hμ
  have hJ := (hL.cpt n).1
  obtain ⟨ν, hν⟩ := hnu (v.adicCompletion k) n (KO v n) hJ
  have cΦ : Continuous fun g => F g * conj (E g) :=
    (hljC k v n t F ht hF.2).continuous.mul (Complex.continuous_conj.comp (hljC k v n t E ht hE.2).continuous)
  have cΦx : Continuous fun κ => F (κ * x) * conj (E (κ * x)) := cΦ.comp (continuous_mul_const x)
  rw [compactMean_eq_integral hc hν hJ hV cΦx, compactMean_eq_integral hc hν hJ hV cΦ]
  refine int_eq ν (nu_int hν hJ cΦx) (nu_int hν hJ cΦ) fun c => ?_
  refine hinv (v.adicCompletion k) μ (KO v) _ hL (hlc2.2 k v) n ν (fun g => ENNReal.ofReal (c * (F g * conj (E g))).re) hν
    (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp (continuous_const.mul cΦ)).measurable) (fun y τ g hy => ?_) x
  rw [cov h0 hF.1 hE.1 y τ g hy, ← ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm, Complex.re_ofReal_mul]

end GeneralLinearForms.Proofs₂.InducedPairingInvariance
