import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.WholeGroupCase
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.NilpotentBilinearMap

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open Module
variable (p)

theorem whole_group_case_of_openSubgroupsAreSurfaceGroups_atEveryPrime (hBAS : BasicProperties₂AtEveryPrime p) (hsurfaceSubgroups : OpenSubgroupSurfaceQuotientAtEveryPrime p) (hCYC : SenOperatorCyclicRelationAtEveryPrime p) (hALT : AlternatingRankLeTwo) : Q1_Cut_atEveryPrime p := by
  intro B c T hT hOne ⟨w, hw, hR⟩
  have hB := hBAS B c T hT ⊤ ⟨inferInstance, isOpen_univ, le_top⟩
  have hS := (hsurfaceSubgroups B c).2 hOne
  have hC := hCYC B c T hT hOne
  obtain ⟨N, hN, hA⟩ := exists_bilinear_nilpotent_part_atEveryPrime c hB hS hC
  have := (hB.sub 0).1
  have := (hB.sub 1).1
  let o : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] ℂ_[p] :=
    (intersectionFormBilin (taAtEveryPrime c) (tbAtEveryPrime c)).compl₁₂ (Submodule.subtype _) (Submodule.subtype _)
  have ho : ∀ φ κ, o φ κ = om p (taAtEveryPrime c) (tbAtEveryPrime c) φ.1 κ.1 := fun _ _ => rfl
  let w' : WeightHomSpan p c.ρ ⊤ 1 := ⟨w, hw⟩
  let A : WeightHomSpan p c.ρ ⊤ 0 → WeightHomSpan p c.ρ ⊤ 1 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 1 := fun φ =>
    N φ - (o φ).smulRight w' + o φ w' • LinearMap.id
  have hAa : ∀ φ κ, A φ κ = N φ κ - o φ κ • w' + o φ w' • κ := fun _ _ => rfl
  let μ : WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] WeightHomSpan p c.ρ ⊤ 0 →ₗ[ℂ_[p]] Dual ℂ_[p] (WeightHomSpan p c.ρ ⊤ 1) :=
    LinearMap.mk₂ ℂ_[p] (fun φ ψ => (o ψ).comp (A φ))
      (fun x y z => LinearMap.ext fun κ => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, hAa, map_add, map_sub, map_smul, smul_eq_mul]; ring)
      (fun a x z => LinearMap.ext fun κ => by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, hAa, map_add, map_sub, map_smul, smul_eq_mul]; ring)
      (fun x y z => LinearMap.ext fun κ => by simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add])
      (fun a x z => LinearMap.ext fun κ => by simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul])
  have hμ : ∀ φ ψ κ, μ φ ψ κ = o ψ (A φ κ) := fun _ _ _ => rfl
  have h3 := hALT ℂ_[p] _ _ μ (fun φ => LinearMap.ext fun κ => by
    rw [hμ, hAa, map_add, map_sub, map_smul, map_smul, ho φ (N φ κ), hA]
    simp [mul_comm]) (fun φ => by
    have h1 : LinearMap.range (μ φ) ≤ LinearMap.range (A φ).dualMap := by
      rintro _ ⟨ψ, rfl⟩
      exact ⟨o ψ, rfl⟩
    have : FiniteDimensional ℂ_[p] (Dual ℂ_[p] (WeightHomSpan p c.ρ ⊤ 1)) := Module.dual_finite
    have : FiniteDimensional ℂ_[p] (LinearMap.range (A φ).dualMap) := FiniteDimensional.finiteDimensional_submodule _
    refine (Submodule.finrank_mono h1).trans ?_
    rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype (WeightHomSpan p c.ρ ⊤ 1)) _).finrank_eq]
    obtain ⟨n1, n2, hn⟩ := hR φ φ.2
    have h2 : (LinearMap.range (A φ)).map (WeightHomSpan p c.ρ ⊤ 1).subtype ≤ Submodule.span ℂ_[p] (Set.range ![n1, n2]) := by
      rintro _ ⟨_, ⟨κ, rfl⟩, rfl⟩
      obtain ⟨f, hf⟩ := hC.2.1 1 ![φ] ![κ] fun i => by simpa using ⟨(hB.sub 0).2 _ φ.2, (hB.sub 1).2 _ κ.2⟩
      obtain ⟨a, b, hab⟩ := hn κ κ.2 f hf
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨![a, b], funext fun v => ?_⟩
      have := hab v
      rw [hN 1 ![φ] ![κ] (by simpa using φ.2) (by simpa using κ.2) f hf v] at this
      simpa [hAa, ho, w'] using this.symm
    have : FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] (Set.range ![n1, n2])) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    exact (Submodule.finrank_mono h2).trans ((finrank_range_le_card _).trans (by simp)))
  set S := Submodule.span ℂ_[p] {y | ∃ x x', y = μ x x'} with hSd
  refine ⟨-(intersectionFormBilin (taAtEveryPrime c) (tbAtEveryPrime c)).flip w, S.dualCoannihilator.map (Submodule.subtype _), Submodule.map_subtype_le _ _,
    ?_, fun n φ κ f hφ hκ hf kf v => ?_⟩
  · have h4 := Subspace.finrank_add_finrank_dualCoannihilator_eq S
    rw [← (Submodule.equivMapOfInjective _ (Submodule.injective_subtype (WeightHomSpan p c.ρ ⊤ 1)) _).finrank_eq]
    omega
  · have hκ1 : ∀ i, κ i ∈ WeightHomSpan p c.ρ ⊤ 1 := fun i => Submodule.map_subtype_le _ _ (hκ i)
    have hz : ∀ i, (N ⟨φ i, hφ i⟩ ⟨κ i, hκ1 i⟩).1 v =
        om p (taAtEveryPrime c) (tbAtEveryPrime c) (φ i) (κ i) * w v - om p (taAtEveryPrime c) (tbAtEveryPrime c) (φ i) w * κ i v := fun i => by
      obtain ⟨k, hk, e⟩ := hκ i
      obtain rfl : (⟨κ i, hκ1 i⟩ : WeightHomSpan p c.ρ ⊤ 1) = k := Subtype.ext e.symm
      have h0 := ad_nondeg1 hB hS (A ⟨φ i, hφ i⟩ ⟨κ i, hκ1 i⟩).2 fun ψ hψ =>
        (Submodule.mem_dualCoannihilator _).1 hk _ (Submodule.subset_span ⟨⟨φ i, hφ i⟩, ⟨ψ, hψ⟩, rfl⟩)
      have h1 := congrFun h0 v
      simp only [hAa, ho, w', Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      linear_combination h1
    have hn := hS.nec n φ κ f (fun i => ⟨(hB.sub 0).2 _ (hφ i), (hB.sub 1).2 _ (hκ1 i)⟩) hf kf
    rw [hN n φ κ hφ hκ1 f hf v]
    simp only [hz, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, zero_mul, zero_sub, LinearMap.neg_apply,
      LinearMap.flip_apply, intersectionFormBilin_apply, neg_mul, Finset.sum_neg_distrib]

end

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
