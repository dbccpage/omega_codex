import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.ThreeDirections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.KoszulHomology.GeneratorDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Curl.WeightZeroDirections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.DepthThreeToAllJets.Curl₂
open AbsoluteGrothendieck.SenOperatorOnFunctions (TotalDegreeBelow TotalAndWeightOneDegreeBelow dy)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient CuspQuotientBidegreeFunctionals BidegreeSpan Ctx)
noncomputable section

theorem mul_sub_mem_quotientBidegreeFunctionals {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ : H0 →* MulAut F} {V : Subgroup F} {D : Set (ℕ × ℕ)} {f f' : F → ℂ_[p]} (h : f ∈ QuotientBidegreeFunctionals p ρ V D)
    (h' : f' ∈ QuotientBidegreeFunctionals p ρ V D) (a : ℂ_[p]) : (fun y => a * (f y - f' y)) ∈ QuotientBidegreeFunctionals p ρ V D := by
  refine ⟨⟨continuous_const.mul (h.1.1.sub h'.1.1), by simp [h.1.2.1, h'.1.2.1], fun y => ?_⟩,
    fun y n hn => by simp only [h.2 y n hn, h'.2 y n hn]⟩
  convert Submodule.smul_mem _ a (sub_mem (h.1.2.2 y) (h'.1.2.2 y)) using 1
  funext v
  simp only [dy, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem eq_sum_translate_sub_of_eq_sum_act {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {V : Subgroup F} {g : ℕ} {α β : Fin g → V} (hV : IsOpenNormalOverN V)
    (hG : Gen p ρ V g α β) {D D' : Set (ℕ × ℕ)} {f : F → ℂ_[p]} {e : Fin g × Bool → F → ℂ_[p]} (hf : f ∈ QuotientBidegreeFunctionals p ρ V D)
    (he : ∀ r, e r ∈ QuotientBidegreeFunctionals p ρ V D') {m : Fin g × Bool → Abelianization V → ℂ_[p]}
    {E : Fin g × Bool → Fin g × Bool → Abelianization V → ℂ_[p]}
    (hm : ∀ i (v : V), m i (Abelianization.of v) = f (v * gn α β i) - f v)
    (hE : ∀ r i (v : V), E r i (Abelianization.of v) = e r (v * gn α β i) - e r v)
    (h : ∀ i, m i = ∑ r, translationAction _ _ (groupAlgebraGeneratorDifference p α β r) (E r i)) :
    ∀ v ∈ V, f v = ∑ r, (tr (gn α β r) (e r) v - e r v) := fun v hv => by
  refine sub_eq_zero.1 (eq_zero_of_kills_of_invariant_generators hV hG (e := fun y => f y - ∑ r, (tr (gn α β r) (e r) y - e r y))
    (hf.1.1.sub (continuous_finsetSum _ fun r _ => (((he r).1.1.comp (continuous_const.mul continuous_id)).sub
      continuous_const).sub (he r).1.1)) (by simp [tr, hf.1.2.1, (he _).1.2.1]) (fun y n hn => ?_) (fun i w => ?_) v hv)
  · simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, hf.2 _ n hn, (he _).2 _ n hn]
  · have h1 := congrFun (h i) (Abelianization.of w)
    rw [hm, Finset.sum_apply, Finset.sum_congr rfl fun r _ => translationAction_generatorDifference_eq α β (hE r i) r w, Finset.sum_sub_distrib] at h1
    linear_combination h1

theorem closedFamiliesAreBoundaries_holds₂ (p : ℕ) [Fact p.Prime] : KoszulClosedFamiliesAreBoundaries p := by
  intro B c V hV g α β hG hg j b
  have hC := FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨X, hX, hF⟩ := exists_weightZero_directions_integrable hC hV hG (j + 1)
  have lo : ∀ i, IsLowerSet (TotalAndWeightOneDegreeBelow i b) := fun i a b h ha =>
    ⟨lt_of_le_of_lt (add_le_add h.1 h.2) ha.1, lt_of_le_of_lt h.2 ha.2⟩
  have hsp : Ideal.span (Set.range (groupAlgebraGeneratorDifference p α β)) ≤ Ideal.span (Set.range (koszulRelatorCoordinate p α β)) := Ideal.span_le.2 (by
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact Ideal.subset_span ⟨(i, true), rfl⟩
    · exact neg_mem_iff.1 (Ideal.subset_span ⟨(i, false), rfl⟩))
  obtain ⟨c0, c1⟩ := koszul_closed_vectors_exact_of_action (translationAction ℂ_[p] (Abelianization V)).toRingHom (groupAlgebraGeneratorDifference p α β) (koszulRelatorCoordinate p α β) X
    (fun i => abelianBidegreePolynomials c.ρ V (TotalAndWeightOneDegreeBelow i b)) j (t := algebraMap ℂ_[p] _ 2⁻¹)
    (by rw [← map_ofNat (algebraMap ℂ_[p] _) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one])
    (fun i a => translationAction_mem_abelianBidegreePolynomials hC hV.1 hV.2.1 (lo i) a)
    (fun i r m hm => ⟨translationAction_sub_one_lowers_degree hC hV.1 hV.2.1 i b _ m hm, by
      rcases r with ⟨r, _ | _⟩
      · show translationAction _ _ (-_) m ∈ _
        rw [map_neg]
        exact neg_mem (translationAction_sub_one_lowers_degree hC hV.1 hV.2.1 i b _ m hm)
      · exact translationAction_sub_one_lowers_degree hC hV.1 hV.2.1 i b _ m hm⟩)
    (fun k => ⟨hX k, hsp (hX k)⟩) (fun k i hi => hF k i b hi)
    (k1 := ⟨0, by omega⟩) (k2 := ⟨1, by omega⟩) (k3 := ⟨2, by omega⟩) (by simp) (by simp) (by simp)
  refine ⟨fun f hf => ?_, fun e he h0 => ?_⟩
  · obtain ⟨m, hm, em, zm⟩ := exists_closed_differences_of_functional hG hf
    obtain ⟨E, hE, zE, eE⟩ := c0 m hm zm
    choose e he ee using fun r => exists_functional_of_closed_differences hC hV hG (j + 1) b (hE r) (zE r)
    exact ⟨e, he, eq_sum_translate_sub_of_eq_sum_act hV hG hf he em ee eE⟩
  · choose E hE eE zE using fun r => exists_closed_differences_of_functional hG (he r)
    obtain ⟨U, hU, zU, eU⟩ := c1 E hE zE fun i => funext_abelianization fun v => by
      rw [Finset.sum_apply]
      refine (Finset.sum_congr rfl fun r _ => translationAction_generatorDifference_eq α β (eE r i) r v).trans ?_
      rw [Finset.sum_sub_distrib, h0 _ v.2, h0 _ (V.mul_mem v.2 (b_coe α β i ▸ (surfaceGenerator α β i).2)), sub_self]
      rfl
    choose u hu eu using fun r s => exists_functional_of_closed_differences hC hV hG (j + 1) b (fun i => (hU r s i).1) (zU r s)
    have hu' := fun r s => mul_sub_mem_quotientBidegreeFunctionals (hu r s) (hu s r) 2⁻¹
    refine ⟨fun r s y => 2⁻¹ * (u r s y - u s r y), fun r s => ⟨hu' r s, funext fun y => ?_⟩,
      fun r => eq_sum_translate_sub_of_eq_sum_act hV hG (he r) (hu' r) (eE r) (fun s i v => ?_) (eU r)⟩
    · simp only [Pi.neg_apply]
      ring
    · have h1 := eu s r i v
      rw [(hU r s i).2, Pi.neg_apply] at h1
      linear_combination (2⁻¹ : ℂ_[p]) * eu r s i v - (2⁻¹ : ℂ_[p]) * h1
end
end AbsoluteGrothendieck.DepthThreeToAllJets.KoszulHomologyDirections
