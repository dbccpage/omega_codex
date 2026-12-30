import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.CubicForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Conjugation.BidegreeInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

namespace AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity AbsoluteGrothendieck.DepthThreeToAllJets.ConjugationDerivative
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M st_M_le)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F} {k : ℕ} {D : Set (ℕ × ℕ)}
set_option linter.unusedSectionVars false

def levelFunctionalsSubmodule (ρ : H0 →* MulAut F) (V : Subgroup F) (k : ℕ) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := Lev p ρ V k D
  add_mem' := by
    rintro f g ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩
    refine ⟨f1.add g1, by simp [f2, g2], fun y r hr => by simp [f3 y r hr, g3 y r hr], fun y => ?_⟩
    obtain ⟨a, ha, ea⟩ := f4 y
    obtain ⟨b, hb, eb⟩ := g4 y
    exact ⟨a + b, Submodule.add_mem _ ha hb, fun v hv => by
      simp only [Pi.add_apply, ← ea v hv, ← eb v hv]; ring⟩
  zero_mem' := ⟨continuous_const, rfl, fun _ _ _ => rfl, fun _ => ⟨0, Submodule.zero_mem _, fun _ _ => by simp⟩⟩
  smul_mem' := by
    rintro c f ⟨f1, f2, f3, f4⟩
    refine ⟨f1.const_smul c, by simp [f2], fun y r hr => by simp [f3 y r hr], fun y => ?_⟩
    obtain ⟨a, ha, ea⟩ := f4 y
    exact ⟨c • a, Submodule.smul_mem _ _ ha, fun v hv => by
      simp only [Pi.smul_apply, smul_eq_mul, ← ea v hv]; ring⟩

theorem monomial_restrict_mem_monomials (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) {N : Subgroup F} (hN : N ≤ V) {d : ℕ × ℕ} {h : V → ℂ_[p]}
    (hh : h ∈ Mon p ρ V d) : (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d :=
  (FirstOrderJetsCompleteCurves.U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV.1 hV.2.1).2.2.2.2.2.1 N hN d h hh

theorem monomialSpan_restrict_mem (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) {N : Subgroup F} (hN : N ≤ V) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeSpan p ρ V D) : (fun v : N => h ⟨v, hN v.2⟩) ∈ BidegreeSpan p ρ N D := by
  induction hh using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, hm⟩ := hm
    exact Submodule.subset_span ⟨d, hd, monomial_restrict_mem_monomials hC hV hN hm⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem mem_quotientBidegreeFunctionals_of_mem_level (hC : Ctx p ρ) (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) :
    f ∈ QuotientBidegreeFunctionals p ρ (st_M p V k) D := by
  refine ⟨⟨hf.1, hf.2.1, fun y => ?_⟩, hf.2.2.1⟩
  obtain ⟨h, hh, e⟩ := hf.2.2.2 y
  convert monomialSpan_restrict_mem hC hV (st_M_le p V k) hh using 1
  exact funext fun v => e ⟨v, st_M_le p V k v.2⟩ v.2

theorem abelianisationKernel_mem_level {z : F} (hz : z ∈ AbelianisationKernel p V) : z ∈ st_M p V k := by
  refine ⟨hz.1, fun l hl hk => ?_⟩
  have h := hz.2 (fun v : V => padicIntToComplexPadic p (l v)) ⟨⟨(SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp
    (continuousOn_iff_continuous_domRestrict.1 hl.1), fun u v => by
      simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, map_add]⟩, fun r hr => by
      have : l r = 0 := hk r hr
      simp only [this, map_zero]⟩
  have h2 := SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe (l z)
  rw [show (SenOperatorRankOne.Stmt.rankOneBaseCp p).ι (l z) = 0 from h, norm_zero] at h2
  rw [norm_eq_zero.1 h2.symm]
  exact dvd_zero _

theorem level_mul_of_mem_abelianisationKernel {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {z : F} (hz : z ∈ AbelianisationKernel p V) (y : F) :
    f (z * y) = f z + f y := by
  obtain ⟨h, hh, e⟩ := hf.2.2.2 y
  have h1 := polynomial_apply_kernel_mul p ρ hh ⟨z, hz.1⟩ 1 hz
  have h2 := e ⟨z, hz.1⟩ (abelianisationKernel_mem_level hz)
  have h3 := e 1 (st_M p V k).one_mem
  simp only [mul_one, OneMemClass.coe_one, one_mul, hf.2.1] at h1 h2 h3
  linear_combination h2 + h1 - h3

theorem apply_conj_of_mem_QQ {h : V → ℂ_[p]} (hh : h ∈ BidegreeSpan p ρ V D) (w v : V) : h (w * v * w⁻¹) = h v := by
  rw [← polynomial_apply_kernel_mul p ρ hh (w * v * w⁻¹ * v⁻¹) v (commutator_mem_abelianisationKernel p w.2 v.2), inv_mul_cancel_right]

theorem twoSidedDifference_mem_level (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {w : F} (hw : w ∈ V) (u : F) :
    (fun y => f (w * y * u) - f (w * u)) ∈ Lev p ρ V k D := by
  refine ⟨(hf.1.comp (by fun_prop)).sub continuous_const, by simp, fun y r hr => ?_, fun y => ?_⟩
  · have := hf.2.2.1 (w * y * u) (u⁻¹ * r * u) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem r hr u⁻¹)
    simp only [mul_assoc, mul_inv_cancel_left] at this ⊢
    rw [this]
  · obtain ⟨a, ha, ea⟩ := hf.2.2.2 (w * y * u)
    obtain ⟨b, hb, eb⟩ := hf.2.2.2 (w * u)
    refine ⟨a - b, Submodule.sub_mem _ ha hb, fun v hv => ?_⟩
    have hm := (FirstOrderJetsCompleteCurves.InductionSteps.st_M_normal p V hV.1 k).conj_mem v hv w
    have e1 := ea (⟨w, hw⟩ * v * ⟨w, hw⟩⁻¹) hm
    have e2 := eb (⟨w, hw⟩ * v * ⟨w, hw⟩⁻¹) hm
    rw [apply_conj_of_mem_QQ ha] at e1
    rw [apply_conj_of_mem_QQ hb] at e2
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left] at e1 e2
    simp only [Pi.sub_apply, mul_assoc]
    linear_combination e1 - e2

theorem translate_mem_level (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {w : F} (hw : w ∈ V) :
    tr w f ∈ Lev p ρ V k D := by
  have := twoSidedDifference_mem_level hV hf hw 1
  simp only [mul_one] at this
  exact this

theorem conj_mem_level₂ (hV : IsOpenNormalOverN V) {f : F → ℂ_[p]} (hf : f ∈ Lev p ρ V k D) {w : F} (hw : w ∈ V) :
    (fun y => f (w * y * w⁻¹)) ∈ Lev p ρ V k D := by
  simpa [hf.2.1] using twoSidedDifference_mem_level hV hf hw w⁻¹

theorem span_range_proj_comp_subtype_eq_top {K X : Type} [Field K] (Q : Submodule K (X → K)) [FiniteDimensional K Q] :
    Submodule.span K (Set.range fun w : X => ((LinearMap.proj w).comp Q.subtype : Q →ₗ[K] K)) = ⊤ :=
  Submodule.span_eq_top_of_ne_zero fun z hz => by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 fun e : (z : X → K) = 0 => hz (Subtype.ext e)
    exact ⟨_, ⟨w, rfl⟩, hw⟩

theorem exists_form_eq_sum_eval {κ : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (hκ : Sup V κ) (Q : Submodule ℂ_[p] (V → ℂ_[p]))
    [FiniteDimensional ℂ_[p] Q] : ∃ c : V →₀ ℂ_[p], ∀ m : F → ℂ_[p], (fun v : V => m v) ∈ Q →
      κ m = ∑ w ∈ c.support, c w * m w := by
  let ev : V → Q →ₗ[ℂ_[p]] ℂ_[p] := fun w => (LinearMap.proj w).comp Q.subtype
  have hs : Submodule.span ℂ_[p] (Set.range ev) = ⊤ := span_range_proj_comp_subtype_eq_top Q
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hs ▸ Submodule.mem_top : (κ.comp (extendByZeroToCoset p V 1)).comp Q.subtype ∈ Submodule.span ℂ_[p] (Set.range ev))
  refine ⟨c, fun m hm => ?_⟩
  have h1 := LinearMap.congr_fun hc ⟨_, hm⟩
  have h2 := hκ (m - xt p V 1 fun v : V => m v) fun v hv => by simp [xt, hv]
  rw [map_sub, sub_eq_zero] at h2
  rw [h2]
  refine h1.symm.trans ?_
  simp [Finsupp.sum, ev, LinearMap.sum_apply]

theorem finite_boundedBidegrees (j b : ℕ) : (TotalAndWeightOneDegreeBelow j b).Finite :=
  ((Set.finite_lt_nat j).prod (Set.finite_lt_nat b)).subset fun d hd =>
    ⟨by have := hd.1; show d.1 < j; omega, hd.2⟩

end
end AbsoluteGrothendieck.DepthThreeToAllJets.LevelOperators
