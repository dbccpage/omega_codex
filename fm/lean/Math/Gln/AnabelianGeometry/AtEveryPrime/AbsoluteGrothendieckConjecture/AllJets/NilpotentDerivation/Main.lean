import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.NilpotentDerivation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.NilpotentDerivation.NaturalWeights

namespace AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem nilpotentPartIsDerivation_of_ts_atEveryPrime (p : ℕ) [Fact p.Prime] (hTS : SemisimplePartExists) : DerivationStepAtEveryPrime p := by
  intro B c T hS V hO j f hf hk
  obtain ⟨hV, hVo, hN⟩ := hO
  have hT := hS.2
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hB := basicProperties_derivative_of_prime_atEveryPrime p B c T hT V ⟨hV, hVo, hN⟩
  have hs := hTS _ _ T
  let S := InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V
  have fd : ∀ j, FiniteDimensional ℂ_[p] (S j) := fun j => by
    have := finiteDimensional_polynomial_functions_atEveryPrime hC hT hV hVo j
    exact Submodule.finiteDimensional_of_le (S₂ := polynomialFunctionSubmodule p V j) fun f hf => hf.1
  have st : ∀ j, ∀ f ∈ S j, T f ∈ S j := fun j f hf => ⟨(hB.st j f hf.1).1, (hB.st j f hf.1).2.2 hf.2⟩
  have Fn' : ∀ {j : ℕ} {f : c.F → ℂ_[p]}, f ∈ S j → f ∈ Fn p (ac p c.ρ) := fun h => finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo h.1
  have := fd j
  have hfS : f ∈ S j := ⟨hf, hk⟩
  have hmem := sub_semisimplePart_apply_mem hs (st j) f hfS
  refine ⟨mem_of_maxGenEigenspace_le (st j) (fun μ e he hμ => ?_) f hfS, hmem.1, hmem.2, ?_, fun h0 => ?_, fun u _ v _ => ?_,
    fun j' f' hf' hk' => ?_⟩
  · by_cases h : ∃ k : ℕ, μ = k
    · obtain ⟨k, rfl⟩ := h
      exact Submodule.subset_span ⟨he.1, he.2, k, hμ⟩
    · rw [maxGenEigenspace_induction_on (st j) (P := fun x => x = 0) rfl
        (fun x hx => eq_zero_of_eigenvalue_ne_natCast_atEveryPrime hC hT hV hVo (not_exists.1 h) j x hx) e he hμ]
      exact zero_mem _
  · have h1 : ∀ g ∈ S j, T g 1 = 0 := fun g hg => by
      have o : (fun _ : c.F => (1 : ℂ_[p])) ∈ Pol p V (j + 1) := mem_polynomial_succ_of_differences continuous_const fun v _ => by
        simp only [sub_self]
        exact (polynomialFunctionSubmodule p V j).zero_mem
      have := (hB.st (j + 1) _ ((polynomialFunctionSubmodule p V (j + 1)).sub_mem (hB.mono j hg.1)
        ((polynomialFunctionSubmodule p V (j + 1)).smul_mem (g 1) o))).2.1 (by simp)
      simpa [hB.one 1] using this
    have := int_nil hs (T' := (0 : Module.End ℂ_[p] ℂ_[p])) (s' := 0) (fun k x hx => by
      obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
      rw [zero_sub, ← neg_smul, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul,
        mul_eq_zero] at hn
      rcases hn with h | h
      · simp [neg_eq_zero.1 (pow_eq_zero_iff'.1 h).1]
      · simp [h]) (LinearMap.proj (1 : c.F)) (st j) (fun g hg => (h1 g hg).symm) f hfS
    simpa using this.symm
  · let Z : Submodule ℂ_[p] (c.F → ℂ_[p]) := S j ⊓ LinearMap.ker (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → c.F))
    have : FiniteDimensional ℂ_[p] Z := Submodule.finiteDimensional_of_le inf_le_left
    have h1 := sub_semisimplePart_apply_mem (S := Z) hs (fun g hg => ⟨st j g hg.1, funext fun v =>
      hB.loc j V hVo g hg.1.1 (fun w hw => congrFun hg.2 ⟨w, hw⟩) v v.2⟩) f ⟨hfS, funext fun v => h0 v v.2⟩
    exact fun v hv => congrFun h1.2 ⟨v, hv⟩
  · let a2 : padicInertiaSubgroup p → c.F × c.F → c.F × c.F := fun σ z => (ac p c.ρ σ z.1, ac p c.ρ σ z.2)
    obtain ⟨T2, hT2⟩ := SenOperatorOnFunctions.SenOperatorExistence.ext_main_atEveryPrime p hC.1.1 (c.F × c.F) a2
    have hder := (SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p hC.1.1 _ a2 T2 hT2).2.2
    have nat := fun (ι : c.F × c.F → c.F) (hι : ∀ σ ∈ (⊤ : Subgroup (padicInertiaSubgroup p)), ∀ z, ι (a2 σ z) = ac p c.ρ σ (ι z)) =>
      SenOperatorOnFunctions.FiniteFunctionAlgebra.senOperatorEquivariance_holds_atEveryPrime p hC.1.1 c.F _ (ac p c.ρ) a2 T T2 ι ⊤ isOpen_univ hι hT hT2
    have nM := nat (fun z => z.1 * z.2) fun σ _ z => (inertiaAction_map_mul σ _ _).symm
    have n1 := nat Prod.fst fun _ _ _ => rfl
    have n2 := nat Prod.snd fun _ _ _ => rfl
    have hs2 := hTS _ _ T2
    have k1 := int_nil hs hs2 (LinearMap.funLeft ℂ_[p] ℂ_[p] fun z : c.F × c.F => z.1 * z.2) (st j)
      (fun g hg => (nM g (Fn' hg)).2) f hfS
    have k2 := bil_nil hs hs hs2 (functionTensor p c.F) (st j) (st j) fun a ha g hg =>
      (hder _ (n1 _ (Fn' ha)).1 _ (n2 _ (Fn' hg)).1).trans (by rw [(n1 _ (Fn' ha)).2, (n2 _ (Fn' hg)).2]; rfl)
    let E := Module.finBasis ℂ_[p] (S j)
    let e : c.F → S j := fun y => ⟨_, InnerNilpotentPart.AdjointOperator.ad_lt hV hfS y⟩
    have ha : ∀ i, (fun y => E.coord i (e y)) ∈ S j := fun i =>
      FirstOrderJetsCompleteCurves.CrossedHomomorphisms.linear_comp_mem_of_pointwise_mem (W := S j) (S j) e (fun w => InnerNilpotentPart.AdjointOperator.mul_right_mem_quotientPolynomialFunctions hfS w) (E.coord i)
    have ex : ∀ y z, f (y * z) = ∑ i, E.coord i (e y) * (E i : c.F → ℂ_[p]) z := fun y z =>
      FirstOrderJetsCompleteCurves.CrossedHomomorphisms.linearMap_apply_eq_sum_coord_mul E (S j).subtype (e y) z
    have e0 : (LinearMap.funLeft ℂ_[p] ℂ_[p] fun z : c.F × c.F => z.1 * z.2) f =
        ∑ i, functionTensor p c.F (fun y => E.coord i (e y)) (E i) := funext fun z => by
      rw [Finset.sum_apply]; exact ex _ _
    have e1 : (fun y => f (y * v)) = ∑ i, (E i : c.F → ℂ_[p]) v • fun y => E.coord i (e y) := funext fun y => by
      rw [ex, Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have e2 : (fun y => f (u * y)) = ∑ i, E.coord i (e u) • (E i : c.F → ℂ_[p]) := funext fun y => by
      rw [ex, Finset.sum_apply]; rfl
    rw [e0, map_sum, Finset.sum_congr rfl fun i _ => k2 _ (ha i) _ (E i).2] at k1
    refine (congrFun k1 (u, v)).symm.trans ?_
    rw [e1, e2, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
    generalize T - SemisimplePart T = n
    simp only [functionTensor, LinearMap.mk₂_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · have := fd j'
    exact bil_nil hs hs hs (LinearMap.mul ℂ_[p] _) (st j) (st j') (fun a ha g hg =>
      (SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p hC.1.1 _ _ T hT).2.2 a (Fn' ha) g (Fn' hg)) f hfS f' ⟨hf', hk'⟩

end

end AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
