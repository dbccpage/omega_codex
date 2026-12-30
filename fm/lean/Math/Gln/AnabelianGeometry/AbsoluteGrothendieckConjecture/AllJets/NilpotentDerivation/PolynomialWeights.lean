import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.NilpotentDerivation.SemisimpleProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.Basic

namespace AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt Fn)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon Ctx WeightHomsKillingCusps)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan cj)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}
  {T : Module.End ℂ_[p] (F → ℂ_[p])} {V : Subgroup F}

def iteratedDifferenceAt (p : ℕ) [Fact p.Prime] (l : List F) (y : F) : (F → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := SenOperatorTraceBound.dif l fun z => f (z * y)
  map_add' _ _ := SenOperatorTraceBound.MagnusExpansion₂.dif_fun_add l _ _
  map_smul' a _ := SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul a l _

theorem continuous_dif_family (l : List F) : ∀ h : V → F → ℂ_[p], (∀ z, Continuous fun u => h u z) →
    Continuous fun u => SenOperatorTraceBound.dif l (h u) := by
  induction l with
  | nil => exact fun h hh => hh 1
  | cons v l ih => exact fun h hh => ih (fun u y => h u (v * y) - h u y) fun z => (hh _).sub (hh _)

theorem exists_finsupp_dual_of_linearIndependent {X : Type} {R : ℕ} {x : Fin R → X → ℂ_[p]} (hx : LinearIndependent ℂ_[p] x) (i : Fin R) :
    ∃ c : X →₀ ℂ_[p], ∀ j, (c.sum fun v a => a * x j v) = if j = i then 1 else 0 := by
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range x)
  let E := Module.Basis.span hx
  have hl : E.coord i ∈ Submodule.span ℂ_[p] (Set.range fun w : X =>
      (LinearMap.proj w).comp (Submodule.span ℂ_[p] (Set.range x)).subtype) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun m hm => by
      rw [show m = 0 from Subtype.ext (funext fun w => (Submodule.mem_iInf _).1 hm w)]
      exact zero_mem _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hl
  refine ⟨c, fun j => ?_⟩
  have h := LinearMap.congr_fun hc (E j)
  rw [Module.Basis.coord_apply, E.repr_self, Finsupp.single_apply] at h
  rw [← h]
  simp [Finsupp.sum, E, Module.Basis.span_apply]

theorem difference_mem_lower_degree (hV : V.Normal) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V (j + 1)) (u : V) :
    (fun y => f (u * y) - f y) ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V j :=
  ⟨⟨(mul_left_mem_polynomial hV hf.1 u).1.sub hf.1.1, fun l hl hn y => by
    simpa only [SenOperatorTraceBound.dif, mul_assoc] using hf.1.2 (u :: l) (List.forall_mem_cons.2 ⟨u.2, hl⟩) (by simp [hn]) y⟩,
    fun y r hr => by beta_reduce; rw [← mul_assoc, hf.2 _ r hr, hf.2 _ r hr]⟩

theorem iteratedDifferenceAt_difference_mem_hom {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ InnerNilpotentPart.AdjointOperator.quotientPolynomialFunctions p V (j + 2)) {l : List F} (hl : ∀ v ∈ l, v ∈ V)
    (hn : l.length = j) (y : F) : (fun u : V => iteratedDifferenceAt p l y fun z => f (u * z) - f z) ∈ HomsKillingCusps p V := by
  have hc := hf.1.1
  refine ⟨⟨continuous_dif_family l _ fun z => by fun_prop, fun u v => ?_⟩, fun r hr => ?_⟩
  · have h1 := SenOperatorOnFunctions.Top.top_dif_two (u : F) v l fun z => f (z * y)
    rw [hf.1.2 _ (by simpa using hl) (by simp [hn]) y] at h1
    simp only [SenOperatorTraceBound.dif, mul_assoc] at h1
    simp only [iteratedDifferenceAt, LinearMap.coe_mk, AddHom.coe_mk, Subgroup.coe_mul, mul_assoc]
    linear_combination -h1
  · show iteratedDifferenceAt p l y _ = 0
    rw [show (fun z => f (r * z) - f z) = 0 from funext fun z => by
      have := hf.2 z (z⁻¹ * r * z) (by simpa using ClosedNormalSubgroupData.nrm.conj_mem (r : F) hr z⁻¹)
      simp only [mul_assoc, mul_inv_cancel_left] at this
      exact sub_eq_zero.2 this, map_zero]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation
