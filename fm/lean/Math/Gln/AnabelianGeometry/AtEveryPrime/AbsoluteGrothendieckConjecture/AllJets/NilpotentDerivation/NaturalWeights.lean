import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.NilpotentDerivation.NaturalWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.HomomorphismWeights

namespace AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon CtxAtEveryPrime WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
variable (hC : CtxAtEveryPrime p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
include hC hT hV hVo

theorem finiteDimensional_polynomial_functions_atEveryPrime (j : ℕ) : FiniteDimensional ℂ_[p] (polynomialFunctionSubmodule p V j) := by
  obtain ⟨S, h1, h2⟩ := (FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV hVo j).2
  exact Submodule.finiteDimensional_of_le (S₂ := S) fun f hf => by
    rw [← SetLike.mem_coe, h2]; exact hf

theorem mem_lower_degree_of_sub_smul_mem_atEveryPrime (j : ℕ) : ∀ μ : ℂ_[p], (∀ k : ℕ, μ ≠ k) → ∀ f ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V (j + 1),
    T f - μ • f ∈ polynomialFunctionSubmodule p V j → f ∈ polynomialFunctionSubmodule p V j := by
  induction j with
  | zero =>
    intro μ hμ f hf h
    rw [FirstOrderJetsCompleteCurves.U.killsQuotientFunctions_holds_atEveryPrime p H0 F ρ hC T hT V hV hVo f fun v hv y => by
      simpa [SenOperatorTraceBound.dif, sub_eq_zero] using hf.1.2 [v] (by simpa using hv) rfl y, zero_sub, neg_mem_iff] at h
    exact ((polynomialFunctionSubmodule p V 0).smul_mem_iff (by simpa using hμ 0)).1 h
  | succ j ih =>
    intro μ hμ f hf h
    obtain ⟨H, R, x, w, hHo, hH0, -, hx, ⟨hx0, hsp⟩, hli⟩ := FirstOrderJetsCompleteCurves.U.frame_basis_atEveryPrime p ρ (SenOperatorOnFunctions.MagnusCoordinates.magnusExpansion_holds₂ p) hC V hVo
    choose c hc using exists_finsupp_dual_of_linearIndependent hli
    have hxE : ∀ i, x i ∈ WeightHomSpan p ρ V (w i) := fun i => Submodule.subset_span ⟨⟨H, hHo, hH0, (hx i).2⟩, hx0 i⟩
    let D : V → F → ℂ_[p] := fun u z => f (u * z) - f z
    let g : Fin R → F → ℂ_[p] := fun i => (c i).sum fun v a => a • D v
    have hg : ∀ i, g i ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V (j + 1) := fun i =>
      Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (difference_mem_lower_degree hV hf v)
    have hR : ∀ u : V, D u - ∑ i, x i u • g i ∈ polynomialFunctionSubmodule p V j := fun u => by
      refine ⟨((polynomialFunctionSubmodule p V (j + 1)).sub_mem (difference_mem_lower_degree hV hf u).1
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hg i).1)).1, fun l hl hn y => ?_⟩
      have h1 := iteratedDifferenceAt_difference_mem_hom hf hl hn y
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hsp _ h1.1 h1.2)
      have h2 : ∀ v, iteratedDifferenceAt p l y (D v) = ∑ i, a i * x i v := fun v => by simpa using (congrFun ha v).symm
      show iteratedDifferenceAt p l y _ = 0
      rw [map_sub, map_sum, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h3 := hc i
      simp only [Finsupp.sum] at h3
      simp only [g, Finsupp.sum, map_smul, map_sum, h2, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_comm]
      simp only [← Finset.mul_sum, mul_left_comm _ (a _), h3]
      simp [mul_comm]
    have := finiteDimensional_polynomial_functions_atEveryPrime hC hT hV hVo j
    obtain ⟨⟨A, hA⟩, -, -⟩ := SenOperatorOnFunctions.Top.senFunctions_innerNilpotentAlgebraStep_holds_atEveryPrime p hC.1.1 F (ac p ρ) T hT
    have hm : ∀ g, g ∈ A ↔ g ∈ Fn p (ac p ρ) := fun g => by rw [← hA]; rfl
    have Fn' : ∀ {j : ℕ} {f : F → ℂ_[p]}, f ∈ Pol p V j → f ∈ Fn p (ac p ρ) := fun h => finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo h
    have xF : ∀ i, xt p V 1 (x i) ∈ Fn p (ac p ρ) := fun i => xt_one_mem_fn_of_isHom_atEveryPrime hC hT hV hVo (hx i).2.1
    have o := SenOperatorOnFunctions.OrderOneCase.extendByZero_one_mul_left p V 1
    have oF := Fn' (SenOperatorOnFunctions.OrderOneCase.mem_Pol_one_of_left_invariant p V _ o (SenOperatorOnFunctions.OrderOneCase.tgt_cont p V hVo _ o))
    classical
    let e : F → polynomialFunctionSubmodule p V j := fun u => if h : u ∈ V then ⟨_, hR ⟨u, h⟩⟩ else 0
    let E := Module.finBasis ℂ_[p] (polynomialFunctionSubmodule p V j)
    have hr : ∀ k, (fun u => E.coord k (e u)) ∈ Fn p (ac p ρ) := fun k => (hm _).1
      (FirstOrderJetsCompleteCurves.CrossedHomomorphisms.linear_comp_mem_of_pointwise_mem (W := polynomialFunctionSubmodule p V j) (Subalgebra.toSubmodule A) e (fun z => by
        have := A.sub_mem (A.mul_mem ((hm _).2 oF) (A.sub_mem ((hm _).2 (Fn' (comp_mul_right_mem_pol hf.1 z))) (A.algebraMap_mem (f z))))
          (A.sum_mem fun i (_ : i ∈ Finset.univ) => A.smul_mem ((hm _).2 (xF i)) (g i z))
        convert (show _ ∈ Subalgebra.toSubmodule A from this) using 1
        funext u
        simp only [e, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, SenOperatorOnFunctions.WeightFrameBasis.extendByZero_one_apply]
        split_ifs <;> simp [D, mul_comm]) (E.coord k))
    obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing_atEveryPrime hC hVo
    have key := derivative_leibniz_on_stable_sets_atEveryPrime hC.1.1 hT (· * ·) (fun σ y z => (inertiaAction_map_mul σ y z).symm) hKo hK (S2 := Set.univ)
      (fun _ _ _ _ => trivial) (ι := Fin R ⊕ Fin _)
      (a := Sum.elim (fun i => xt p V 1 (x i)) fun k u => E.coord k (e u))
      (g := Sum.elim g fun k => (E k : F → ℂ_[p])) (by rintro (i | k); exacts [xF i, hr k])
      (by rintro (i | k); exacts [Fn' (hg i).1, Fn' (E k).2]) (Fn' hf.1) (Fn' (polynomialFunctionSubmodule p V 0).zero_mem) (Fn' hf.1)
      fun u hu z _ => by
        have h1 := FirstOrderJetsCompleteCurves.CrossedHomomorphisms.linearMap_apply_eq_sum_coord_mul E (polynomialFunctionSubmodule p V j).subtype (e u) z
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Submodule.subtype_apply] at h1 ⊢
        rw [← h1]
        simp [e, dif_pos (show u ∈ V from hu), D, SenOperatorOnFunctions.WeightFrameBasis.extendByZero_one_apply]
    have hst := fun j => (FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim_atEveryPrime p H0 F ρ hC T hT V hV hVo j).1
    have h4 : ∀ u : V, ∑ i, x i u • (T (g i) - (μ - w i) • g i) ∈ polynomialFunctionSubmodule p V j := fun u => by
      have h5 : (fun z => (T f - μ • f) (u * z) - (T f - μ • f) z) ∈ polynomialFunctionSubmodule p V j :=
        ⟨(mul_left_mem_polynomial hV h u).1.sub h.1, fun l hl hn y => by
          simpa only [SenOperatorTraceBound.dif, mul_assoc] using h.2 (u :: l) (List.forall_mem_cons.2 ⟨u.2, hl⟩) (by simp [hn]) y⟩
      convert (polynomialFunctionSubmodule p V j).sub_mem ((polynomialFunctionSubmodule p V j).add_mem h5 ((polynomialFunctionSubmodule p V j).smul_mem μ (hR u)))
        (Submodule.sum_mem _ fun k (_ : k ∈ Finset.univ) => (polynomialFunctionSubmodule p V j).add_mem
          ((polynomialFunctionSubmodule p V j).smul_mem (T (fun u => E.coord k (e u)) u) (E k).2)
          ((polynomialFunctionSubmodule p V j).smul_mem (E.coord k (e u)) (hst j _ (E k).2).2.1)) using 1
      funext z
      have h6 := key u u.2 z trivial
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, fun i => senOperator_xt_one_of_mem_ew_atEveryPrime hC hT hV hVo (hxE i), map_zero,
        Pi.zero_apply, Pi.smul_apply, xt_one_apply_coe, smul_eq_mul, Int.cast_natCast] at h6
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, D]
      have h7 : ∑ i, x i u * (T (g i) z - (μ - w i) * g i z) =
          ∑ i, (w i * x i u * g i z + x i u * T (g i) z) - μ * ∑ i, x i u * g i z := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linear_combination h7 - h6
    have h8 : ∀ i, g i ∈ polynomialFunctionSubmodule p V j := fun i => ih (μ - w i) (fun k hk => hμ (k + w i) (by
      push_cast; linear_combination hk)) _ (hg i) (by
        convert Submodule.sum_mem _ fun v (_ : v ∈ (c i).support) => (polynomialFunctionSubmodule p V j).smul_mem (c i v) (h4 v) using 1
        have h3 := hc i
        simp only [Finsupp.sum] at h3
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp [← Finset.sum_smul, h3])
    refine mem_polynomial_succ_of_differences hf.1.1 fun v hv => ?_
    have := (polynomialFunctionSubmodule p V j).add_mem (hR ⟨v, hv⟩)
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => (polynomialFunctionSubmodule p V j).smul_mem (x i ⟨v, hv⟩) (h8 i))
    rwa [sub_add_cancel] at this

theorem eq_zero_of_eigenvalue_ne_natCast_atEveryPrime {μ : ℂ_[p]} (hμ : ∀ k : ℕ, μ ≠ k) (j : ℕ) : ∀ f ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V j, T f - μ • f = 0 → f = 0 := by
  induction j with
  | zero => exact fun f hf _ => funext fun y => by simpa [SenOperatorTraceBound.dif] using hf.1.2 [] (by simp) rfl y
  | succ j ih => exact fun f hf h => ih f ⟨mem_lower_degree_of_sub_smul_mem_atEveryPrime hC hT hV hVo j μ hμ f hf (h ▸ zero_mem _), hf.2⟩ h

end

end AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
