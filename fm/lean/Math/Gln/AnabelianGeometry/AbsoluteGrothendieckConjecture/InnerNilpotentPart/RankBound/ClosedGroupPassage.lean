import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.AdjointOperator.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets AbsoluteGrothendieck.InnerNilpotentPart.AdjointOperator
noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B)

theorem rk_pol (V : Subgroup B.F) (j : ℕ) (g : B.F → ℂ_[p]) :
    g ∘ c.pr ∈ quotientPolynomialFunctions p (V.comap c.pr) j ↔ g ∈ Pol p V j := by
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    refine ⟨(isQuotientMap_pr c).continuous_iff.2 h1, fun l hl hn y => ?_⟩
    obtain ⟨l', h3, rfl⟩ := exists_list_lift_of_mem_map c.pr (V.comap c.pr) l (by
      rwa [Subgroup.map_comap_eq_self_of_surjective c.pr_surjective₅])
    obtain ⟨y, rfl⟩ := c.pr_surjective₅ y
    rw [← dif_comp_map]
    simpa only [Function.comp_apply, map_mul] using h2 l' h3 (by simpa using hn) y
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1.comp c.pr_cont, fun l hl hn y => ?_⟩, fun y r hr => ?_⟩
    · have := h2 (l.map c.pr) (fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact hl u hu) (by simpa using hn) (c.pr y)
      rw [← dif_comp_map] at this
      simpa only [Function.comp_apply, map_mul] using this
    · simp only [Function.comp_apply, map_mul, (c.pr_ker r).2 hr, mul_one]

theorem adl_mapDomain_comp_proj (L : c.F →₀ ℂ_[p]) (g : B.F → ℂ_[p]) :
    adjointDualOperator p (L.mapDomain c.pr) g ∘ c.pr = adjointDualOperator p L (g ∘ c.pr) := by
  funext y
  show (L.mapDomain c.pr).sum (fun v a => a * (g (v * c.pr y) - g (c.pr y * v))) =
    L.sum fun v a => a * (g (c.pr (v * y)) - g (c.pr (y * v)))
  rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => by ring)]
  simp only [map_mul]

theorem depthThreeInnerClosedGroup_of_uniform (hU : DepthThreeInnerOfUniform p) (hFin : ClosedGroupPolynomialsFinite p) : DepthThreeInnerClosedGroup p := by
  classical
  intro B T hUf hT V hVn hVo
  obtain ⟨c, -, -⟩ := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group p B
  have hp2 : p ≠ 2 := c.hyp.1.1
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p hp2 c.F (ac p c.ρ)
  have hWn : (V.comap c.pr).Normal := hVn.comap _
  have hWo : IsOpen ((V.comap c.pr : Subgroup c.F) : Set c.F) := hVo.preimage c.pr_cont
  have hN : (FirstOrderJetsCompleteCurves.ClosedNormalSubgroupData.N : Subgroup c.F) ≤ V.comap c.pr := fun r hr => by
    rw [Subgroup.mem_comap, (c.pr_ker r).2 hr]
    exact V.one_mem
  obtain ⟨l, hl, -⟩ := hU B c T' hUf hT'
  obtain ⟨⟨hl1, hl2⟩, -⟩ := hl _ hWn hWo hN
  set L := (l (V.comap c.pr)).mapDomain Subtype.val with hL
  have hFP := (FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p B.H0 c.F c.ρ (FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds (p := p) B c) T' hT' _ hWn hWo 3).1
  have hnat : ∀ g ∈ Pol p V 3, T' (g ∘ c.pr) = T g ∘ c.pr := fun g hg =>
    (FiniteFunctionAlgebra.senOperatorEquivariance_holds p hp2 B.F c.F _ _ T T' c.pr B.H0 c.hyp.1.2.1 (fun σ hσ y => by
      simp only [ac, dif_pos hσ, c.pr_eq]) hT hT' g (hFin B V hVo 3 g hg)).2
  have hstep : ∀ g ∈ Pol p V 3, (T - adjointDualOperator p (L.mapDomain c.pr)) g ∈ Pol p V 3 ∧
      (T' - adjointDualOperator p L) (g ∘ c.pr) = (T - adjointDualOperator p (L.mapDomain c.pr)) g ∘ c.pr := by
    intro g hg
    have e : (T' - adjointDualOperator p L) (g ∘ c.pr) = (T - adjointDualOperator p (L.mapDomain c.pr)) g ∘ c.pr := by
      rw [LinearMap.sub_apply, hnat g hg, ← adl_mapDomain_comp_proj]
      rfl
    have h1 := (rk_pol c V 3 g).2 hg
    refine ⟨(rk_pol c V 3 _).1 ?_, e⟩
    rw [← e]
    refine Submodule.sub_mem _ ⟨(hFP _ h1.1).2.1, ?_⟩ (adl_mem_polynomialFunctions hWn L h1)
    rw [hnat g hg]
    intro y r hr
    simp only [Function.comp_apply, map_mul, (c.pr_ker r).2 hr, mul_one]
  refine ⟨L.mapDomain c.pr, fun y hy => ?_, fun κ hκ κ' hκ' => ?_, fun f hf w hw => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hu)
    exact v.2
  · rw [finsuppEval_mapDomain, hL, finsuppEval_mapDomain]
    obtain ⟨H, hHo, hH0, ⟨hc, hm⟩, he⟩ := hκ
    have e : (fun v : V.comap c.pr => κ' (c.pr v)) = fun v : V.comap c.pr => κ ⟨c.pr v, v.2⟩ :=
      funext fun v => hκ' ⟨c.pr v, v.2⟩
    rw [e]
    refine hl1 _ ⟨⟨H, hHo, hH0, ⟨hc.comp ((c.pr_cont.comp continuous_subtype_val).subtype_mk _), fun u v => ?_⟩,
      fun σ hσ u h => ?_⟩, fun r hr => ?_⟩
    · rw [← hm]
      exact congrArg κ (Subtype.ext (map_mul c.pr _ _))
    · have h' : B.ρ σ (c.pr u) ∈ V := by rw [← c.pr_eq]; exact h
      rw [← he σ hσ ⟨c.pr u, u.2⟩ h']
      exact congrArg κ (Subtype.ext (c.pr_eq σ u))
    · have e1 : (⟨c.pr r, r.2⟩ : V) = 1 := Subtype.ext ((c.pr_ker r).2 hr)
      have e2 := hm 1 1
      rw [mul_one] at e2
      show κ _ = 0
      rw [e1]
      linear_combination -e2
  · obtain ⟨w, rfl⟩ := c.pr_surjective₅ w
    have h1 := (rk_pol c V 3 f).2 hf
    have h2 := hl2 _ h1.1 h1.2 ⟨w, hw⟩
    obtain ⟨s1, e1⟩ := hstep f hf
    obtain ⟨s2, e2⟩ := hstep _ s1
    obtain ⟨-, e3⟩ := hstep _ s2
    rw [fallingFactorialOperator_three_apply, e1, e2, e3] at h2
    rw [fallingFactorialOperator_three_apply]
    exact h2
end
end AbsoluteGrothendieck.InnerNilpotentPart.RankLeTwo
