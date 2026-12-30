import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionalWeights.FrameExpansion

namespace AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn exponentBidegree)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps Frame)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}
open AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule (boundedExponents translationDifferenceCombination monomialExtendByZero supp_S)
open MvPolynomial
variable {H : Subgroup (padicInertiaSubgroup p)} {R : ℕ} {x : Fin R → V → ℂ_[p]} {w : Fin R → ℕ}

theorem exists_coeffForms_eq_mvPolynomial_coeff (hFr : Frame p ρ V H x w) :
    ∃ κ : (Fin R →₀ ℕ) → (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ s : Fin R →₀ ℕ, SupportedInBidegrees p ρ V {exponentBidegree w s} (κ s)) ∧
      ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (m : F → ℂ_[p]),
        (∀ v : V, m v = MvPolynomial.eval (fun i => x i v) Φ) → κ s m = MvPolynomial.coeff s Φ := by
  let e : MvPolynomial (Fin R) ℂ_[p] →ₗ[ℂ_[p]] (V → ℂ_[p]) :=
    { toFun := fun Φ v => eval (fun i => x i v) Φ
      map_add' := fun Φ Ψ => by funext v; simp
      map_smul' := fun a Φ => by funext v; simp [smul_eq_C_mul] }
  obtain ⟨L, hL⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun Φ h => hFr.2.2.2.2.2.1 Φ fun v => congrFun h v)
  have key : ∀ (s : Fin R →₀ ℕ) (Φ : MvPolynomial (Fin R) ℂ_[p]) (m : F → ℂ_[p]),
      (∀ v : V, m v = MvPolynomial.eval (fun i => x i v) Φ) →
      ((lcoeff ℂ_[p] s).comp (L.comp (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F)))) m = coeff s Φ := by
    intro s Φ m h
    have h1 : LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → F) m = e Φ := funext h
    have h2 : L (e Φ) = Φ := LinearMap.congr_fun hL Φ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, lcoeff_apply]
  refine ⟨_, fun s => ⟨fun m hm => ?_, fun d hd m hm => ?_⟩, key⟩
  · rw [key s 0 m fun v => by rw [hm v v.2, map_zero], coeff_zero]
  · obtain ⟨Φ, h1, h2⟩ := (hFr.2.2.2.2.2.2 {d} _).1 (monomial_mem_bidegreeSpan p ρ V (D := {d}) (d := d) rfl hm)
    rw [key s Φ m h2]
    refine notMem_support_iff.1 fun h => hd ?_
    have h3 : exponentBidegree w s = d := h1 s h
    exact h3.symm

theorem exists_open_inertia_stable_abelianisationKernel (hC : Ctx p ρ) (hVo : IsOpen (V : Set F)) : ∃ H : Subgroup (padicInertiaSubgroup p),
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ H, ∀ z ∈ AbelianisationKernel p V, ac p ρ σ z ∈ AbelianisationKernel p V := by
  obtain ⟨H, hHo, hH0, hK, hsp⟩ := hC.1.2.2.2.2.2 V hVo
  refine ⟨H, hHo, fun σ hσ z hz => ?_⟩
  obtain ⟨h, h0⟩ := hz
  rw [ac, dif_pos (hH0 hσ)]
  have h1 := (hK ⟨σ, hH0 hσ⟩ hσ z).2 h
  refine ⟨h1, fun φ hφ => ?_⟩
  obtain ⟨n, a, ψ, k, hψ, rfl⟩ := hsp φ hφ.1 hφ.2
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(hψ i).1.2 ⟨σ, hH0 hσ⟩ hσ ⟨z, h⟩ h1, h0 _ ⟨(hψ i).1.1, (hψ i).2⟩,
    show ∀ τ : padicInertiaSubgroup p, τ • (0 : ℂ_[p]) = 0 from fun τ => smul_zero τ, mul_zero, mul_zero]

theorem apply_mul_N_of_mem_QQ {D : Set (ℕ × ℕ)} {h : V → ℂ_[p]} (hFr : Frame p ρ V H x w) (hh : h ∈ BidegreeSpan p ρ V D) (v n : V)
    (hn : (n : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F)) : h (v * n) = h v := by
  obtain ⟨Φ, -, h2⟩ := (hFr.2.2.2.2.2.2 D _).1 hh
  rw [h2, h2]
  congr 2
  funext i
  rw [(hFr.2.2.2.1 i).2.1.2, hFr.2.2.2.2.1.1 i n hn, add_zero]

theorem bidegree_snd_mul_monomial_one {d : ℕ × ℕ} {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V d) : (d.2 : ℂ_[p]) * m 1 = 0 := by
  obtain ⟨l0, l1, -, e1, -, m1, rfl⟩ := hm
  cases l1 with
  | nil => rw [← e1]; simp
  | cons φ l => rw [List.prod_cons, Pi.mul_apply, Pi.mul_apply, (m1 φ (by simp)).2 1 (one_mem _)]; ring

theorem senOperator_xt_monomial (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    {d : ℕ × ℕ} {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V d) : T (xt p V 1 m) = (d.2 : ℂ_[p]) • xt p V 1 m := by
  obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds p H0 F ρ hC V hV hVo
  obtain ⟨Φ, h1, h2⟩ := (hFr.2.2.2.2.2.2 {d} _).1 (monomial_mem_bidegreeSpan p ρ V (D := {d}) (d := d) rfl hm)
  have e : m = ∑ s ∈ Φ.support, coeff s Φ • fun v : V => ∏ i, x i v ^ s i := by
    funext v
    rw [h2, SenOperatorOnFunctions.SenLeibnizRule.eval_eq_sum_of_support_subset Φ.support Φ fun _ h => h, Finset.sum_apply]; rfl
  show T (extendByZeroLinear p V m) = _ • extendByZeroLinear p V m
  rw [congrArg (extendByZeroLinear p V) e, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h3 : exponentBidegree w s = d := h1 s hs
  have h4 : T (extendByZeroLinear p V fun v : V => ∏ i, x i v ^ s i) =
      ((exponentBidegree w s).2 : ℂ_[p]) • extendByZeroLinear p V fun v : V => ∏ i, x i v ^ s i := (monomialExtendByZero_mem_and_eigenvector hC hT hV hVo hFr s).2
  rw [map_smul, map_smul, h4, h3, smul_comm]

theorem exists_functional_eq_monomial_sub_one (hC : Ctx p ρ) (hV : V.Normal) (hVo : IsOpen (V : Set F)) (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V)
    {d : ℕ × ℕ} {m : V → ℂ_[p]} (hm : m ∈ Mon p ρ V d) :
    ∃ f ∈ QuotientBidegreeFunctionals p ρ V {d' | d' < d}, ∀ v : V, f v = m v - m 1 := by
  classical
  obtain ⟨H, R, x, w, hFr⟩ := frameExists_holds p H0 F ρ hC V hV hVo
  obtain ⟨-, hco, -, -, hdf, -⟩ := bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo
  have hq := monomial_mem_bidegreeSpan p ρ V (D := {d}) rfl hm
  let g : F ⧸ V → F := fun q => if q = 1 then 1 else q.out
  have hg : ∀ q, (g q : F ⧸ V) = q := fun q => by
    simp only [g]; split_ifs with h
    · rw [h]; rfl
    · exact QuotientGroup.out_eq' q
  have hr : ∀ y : F, y * (g y)⁻¹ ∈ V := fun y => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg, mul_inv_cancel]
  have hl : ∀ (v : V) (y : F), ((v * y : F) : F ⧸ V) = y := fun v y => by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 v.2, one_mul]
  have h1 : ∀ v : V, (⟨v * (g (v : F))⁻¹, hr v⟩ : V) = v := fun v => Subtype.ext (by
    simp only [g, (QuotientGroup.eq_one_iff _).2 v.2, if_true, inv_one, mul_one])
  have := QuotientGroup.discreteTopology hVo
  have hc : Continuous fun y : F => g y := 
    (continuous_of_discreteTopology (f := g)).comp QuotientGroup.continuous_mk
  refine ⟨fun y => m ⟨y * (g y)⁻¹, hr y⟩ - m 1, ⟨⟨?_, ?_, fun y => ?_⟩, fun y n hn => ?_⟩,
    fun v => by simp only [h1]⟩
  · exact ((hco _ _ hq).comp ((continuous_id.mul hc.inv).subtype_mk _)).sub continuous_const
  · exact sub_eq_zero.2 (congrArg m (h1 1))
  · convert hdf d m hm ⟨y * (g y)⁻¹, hr y⟩ using 1
    funext v
    simp only [dy, h1]
    rw [sub_sub_sub_cancel_right]
    congr 2
    exact Subtype.ext (by simp only [hl, Subgroup.coe_mul, mul_assoc])
  · have e : ((y * n : F) : F ⧸ V) = y := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (hN hn), mul_one]
    have hn' := ClosedNormalSubgroupData.nrm.conj_mem n hn (g y)
    simp only
    rw [← apply_mul_N_of_mem_QQ hFr hq ⟨y * (g y)⁻¹, hr y⟩ ⟨_, hN hn'⟩ hn']
    congr 2
    exact Subtype.ext (by simp [e, mul_assoc])

theorem exists_eigenfunctional_eq_monomial_sub_one (hC : Ctx p ρ) (hT : IsSen p (ac p ρ) T) (hV : V.Normal) (hVo : IsOpen (V : Set F))
    (hN : (ClosedNormalSubgroupData.N : Subgroup F) ≤ V) (d : ℕ × ℕ) (m : V → ℂ_[p]) (hm : m ∈ Mon p ρ V d) :
    ∃ f ∈ QuotientBidegreeFunctionals p ρ V {d' | d' < d}, (∀ v : V, f v = m v - m 1) ∧ ∀ v : V, T f v = (d.2 : ℂ_[p]) * f v := by
  obtain ⟨f, hf, e⟩ := exists_functional_eq_monomial_sub_one hC hV hVo hN hm
  obtain ⟨-, -, -, -, -, -, -, hxt, hSP, -⟩ := bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo
  refine ⟨f, hf, e, fun v => ?_⟩
  have hf' : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow (d.1 + d.2)) := ⟨hf.1.1, hf.1.2.1, fun y => bidegreeSpan_mono p ρ V (fun d' h => by
    have := Prod.lt_iff.1 h
    simp only [TotalDegreeBelow, Set.mem_setOf_eq]; omega) (hf.1.2.2 y)⟩
  have hj : ∀ d' : ℕ × ℕ, d'.1 + d'.2 ≤ d.1 + d.2 → ∀ m' ∈ Mon p ρ V d', m' ∈ BidegreeSpan p ρ V (TotalDegreeBelow (d.1 + d.2 + 1)) :=
    fun d' h m' hm' => monomial_mem_bidegreeSpan p ρ V (Nat.lt_succ_of_le h) hm'
  have hg := hxt _ _ (sub_mem (hj d le_rfl m hm) (Submodule.smul_mem _ (m 1) (hj (0, 0) (by simp) 1 one_mem_monomials_zero_zero))) 1
  obtain ⟨K, hKo, hK⟩ := exists_open_subgroup_stabilizing hC hVo
  rw [derivative_congr_on_stable_set hC.1.1 hT (finiteFunction_of_mem_polynomial hC hT hV hVo (hSP _ hf')) (finiteFunction_of_mem_polynomial hC hT hV hVo hg) hKo hK
    (fun y hy => ((e ⟨y, hy⟩).trans (by simp)).trans (xt_one_apply_coe (m - m 1 • 1) ⟨y, hy⟩).symm) v v.2]
  show T (extendByZeroLinear p V (m - m 1 • 1)) v = _
  rw [map_sub, map_smul, map_sub, map_smul]
  show T (xt p V 1 m) v - m 1 • T (xt p V 1 1) v = _
  rw [senOperator_xt_monomial hC hT hV hVo hm, senOperator_xt_monomial hC hT hV hVo one_mem_monomials_zero_zero, e, Pi.smul_apply, xt_one_apply_coe, mul_sub, bidegree_snd_mul_monomial_one hm]
  simp

end
end AbsoluteGrothendieck.DepthThreeToAllJets.FunctionalWeights
