import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Conjugation.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.Conjugation.BidegreeInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem conjugationShiftsByDirection_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : ConjugationShiftsByDirectionAtEveryPrime p := by
  intro B c T hS V hO q
  obtain ⟨hV, hVo, hN⟩ := hO
  have hT := hS.2
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  obtain ⟨hfin, -, -, -, -, -, -, hxt, polarization_condition, -⟩ := FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds_atEveryPrime p B.H0 c.F c.ρ hC V hV hVo
  let a0 : (V → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (LinearMap.proj q).comp (T.comp (extendByZeroToCoset p V q))
  let a : (c.F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := a0.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] Subtype.val)
  have ha : ∀ m : c.F → ℂ_[p], a m = a0 fun v : V => m v := fun _ => rfl
  refine ⟨a, ⟨fun m hm => ?_, fun d hd m hm => ?_⟩, fun φ _ m hm => ?_, fun j b f hf => ⟨⟨⟨?_, ?_, fun y => ?_⟩, ?_⟩,
    fun V0 hO0 hz0 z hz => ?_⟩⟩
  · rw [ha, show (fun v : V => m v) = 0 from funext fun v => hm v v.2, map_zero]
  · obtain ⟨l0, l1, e0, e1, m0, m1, e⟩ := hm
    rw [ha, e, ← List.prod_append]
    refine (extend_list_prod_mem_and_apply_eq_zero_atEveryPrime hC hT hV hVo q (l0 ++ l1) fun φ hφ => ?_).2 fun hn => hd ?_
    · rcases List.mem_append.1 hφ with h | h
      exacts [ew_le_homSubmodule 0 (Submodule.subset_span (m0 φ h)), ew_le_homSubmodule 1 (Submodule.subset_span (m1 φ h))]
    · rw [List.length_append, e0, e1] at hn
      obtain ⟨d1, d2⟩ := d
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hn ⊢
      omega
  · rw [ha, show (fun v : V => m v) = φ from funext hm]; rfl
  · have := hf.1.1
    fun_prop
  · simpa using hf.1.2.1
  · convert cj_mem_QQ_atEveryPrime hC hT hV hVo q⁻¹ (hf.1.2.2 (q * y * q⁻¹)) using 1
    funext v
    simp [cj, dy, mul_assoc]
  · intro y r hr
    simpa only [mul_assoc, inv_mul_cancel_left] using hf.2 (q * y * q⁻¹) _ (ClosedNormalSubgroupData.nrm.conj_mem r hr q)
  have hD : TotalAndWeightOneDegreeBelow j b ⊆ TotalDegreeBelow j := fun d hd => hd.1
  have := hfin (TotalAndWeightOneDegreeBelow j b) (((Set.finite_Iio j).prod (Set.finite_Iio j)).subset fun d hd =>
    ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hd.1, lt_of_le_of_lt (Nat.le_add_left _ _) hd.1⟩)
  have hP : f ∈ Pol p V (j + 1) := polarization_condition j ⟨hf.1.1, hf.1.2.1, fun y => bidegree_polynomials_mono hD (hf.1.2.2 y)⟩
  let E := Module.finBasis ℂ_[p] (BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow j b))
  let e : c.F → BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow j b) := fun y => ⟨dy p V f y, hf.1.2.2 y⟩
  let g := fun i (y : c.F) => E.coord i (e y)
  have hg : ∀ i, g i ∈ Pol p V (j + 1) := fun i => by
    have hl : E.coord i ∈ Submodule.span ℂ_[p] (Set.range fun w : V =>
        (LinearMap.proj w).comp (BidegreeSpan p c.ρ V (TotalAndWeightOneDegreeBelow j b)).subtype) :=
      FiniteDimensional.mem_span_of_iInf_ker_le_ker fun m hm => by
        rw [show m = 0 from Subtype.ext (funext fun w => (Submodule.mem_iInf _).1 hm w)]
        exact zero_mem _
    show (fun y => E.coord i (e y)) ∈ polynomialFunctionSubmodule p V (j + 1)
    generalize E.coord i = l at hl
    induction hl using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, rfl⟩ := h
      exact (polynomialFunctionSubmodule p V (j + 1)).sub_mem (mul_left_mem_polynomial hV hP w) (mem_polynomial_succ_of_differences (f := fun _ => f w) continuous_const fun v _ => by
        simp only [sub_self]
        exact (polynomialFunctionSubmodule p V j).zero_mem)
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => exact Submodule.smul_mem _ c h1
  have hsum : ∀ y, dy p V f y = ∑ i, g i y • (E i : V → ℂ_[p]) := fun y => by
    have := congrArg Subtype.val (E.sum_repr (e y))
    rw [Submodule.coe_sum] at this
    exact this.symm
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing_cosets_atEveryPrime hC hVo
  obtain ⟨H, hHo, hH⟩ := exists_open_ac_stable_abelianisationKernel_atEveryPrime hC hO0.1 hO0.2.1
  have cq : ∀ u ∈ Pol p V (j + 1), (fun y => u (q * y * q⁻¹)) ∈ Fn p (ac p c.ρ) := fun u hu =>
    finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (mul_left_mem_polynomial hV (comp_mul_right_mem_pol hu q⁻¹) q)
  have z0 := finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo ((polynomialFunctionSubmodule p V 0).zero_mem)
  have key := derivative_leibniz_on_stable_sets_atEveryPrime hC.1.1 hT (fun y z => y * z * y⁻¹) (fun σ y z => by rw [inertiaAction_map_mul, inertiaAction_map_mul, inertiaAction_map_inv])
    (SenOperatorOnFunctions.FiniteFunctionAlgebra.alg_open_inf p hKo hHo) (fun σ hσ => hK q σ hσ.1) (fun σ hσ => hH σ hσ.2)
    (a := fun i => xt p V q (E i)) (g := fun i y => g i (q * y * q⁻¹))
    (fun i => finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo (hxt j _ (bidegree_polynomials_mono hD (E i).2) q)) (fun i => cq _ (hg i))
    (finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo hP) z0 z0 (fun y hy z hz => by
      have h1 := congrFun (hsum (q * z * q⁻¹)) ⟨y * q⁻¹, hy⟩
      have h2 := (hz0 _ (conj_mem_abelianisationKernel_of_normal hO0.1 hz y)).2 (y * q⁻¹)
      simp only [dy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at h1 h2
      simp only [xt_apply_of_mul_inv_mem q _ y hy, Pi.zero_apply, sub_zero, mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h1, h2]
      ring) q (by simp) z hz
  have e1 : (fun y => f (q * y * q⁻¹)) = ∑ i, (E i : V → ℂ_[p]) 1 • fun y => g i (q * y * q⁻¹) := by
    funext y
    have := congrFun (hsum (q * y * q⁻¹)) 1
    simp only [dy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, OneMemClass.coe_one, one_mul, hf.1.2.1,
      sub_zero] at this ⊢
    rw [this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : DifferenceContractionEnd a f (q * z * q⁻¹) = ∑ i, g i (q * z * q⁻¹) * T (xt p V q (E i)) q := by
    show a0 (dy p V f (q * z * q⁻¹)) = _
    rw [hsum, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [e1, e2, map_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  simp only [map_zero, Pi.zero_apply, sub_zero, xt_apply_self] at key
  rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  ring

end

end AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
