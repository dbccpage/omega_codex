import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part40

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open ProPGrothendieck.TowerLevels₃

theorem curve_descends {p : ℕ} [Fact p.Prime] {k Q E : Type} [Field k] [Algebra k (PadicAlgCl p)]
    [Algebra.IsAlgebraic k (PadicAlgCl p)] [Group Q] [TopologicalSpace Q] [ProPGrothendieck.MeasureValuedCocycles.Pf Q] [Group E]
    [TopologicalSpace E] [ProPGrothendieck.MeasureValuedCocycles.Pf E] {j : Q →* E} {π : E →* Gal(PadicAlgCl p/k)} {κ : E →* MulAut Q}
    {r : E →* AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p} (hp : p ≠ 2) (hk : ProPGrothendieck.IsSubPadic p k) (exact : ProPGrothendieck.TowerLevels₃.IsGaloisExtensionBy j π κ)
    (hπ : Function.Surjective π) (hr : Continuous r) (hπr : ∀ e, ⇑(r e) = π e)
    (h : ProPGrothendieck.MarkedSurfaceGroups.ActsAsOnCurve p κ r Set.univ {p} {{1}}) : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} {{1}} j π := by
  have ⟨hj, hinj, _, _, _, hκ⟩ := exact
  have hc : Continuous fun z : E × Q => κ z.1 z.2 := (hj.isClosedEmbedding hinj).isInducing.continuous_iff.2 <|
    ((continuous_fst.mul hj.snd').mul continuous_fst.inv).congr fun z => (hκ z.1 z.2).symm
  obtain ⟨T, type, inertia, near⟩ := ProPGrothendieck.MotivicMarkedExtensions.W.tt_tw (κ := κ) hp hr (fun x => hc.comp (.prodMk_left x)) ⊤ h
  have kept : ProPGrothendieck.TowerLevels₃.IsStableUnderAction κ (⋃₀ ProPGrothendieck.TowerLevels₃.PlaceStabilizers (PadicAlgCl p) T.af) := by
    rw [inertia, Set.sUnion_singleton]
    rintro e _ rfl
    exact map_one (κ e)
  obtain ⟨T', Φ, type', inertia', semilinear, hΦ⟩ :=
    levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM p _ Q hp ⟨.id _⟩ k E j π κ hk exact
      {p} _ T ⟨.id _⟩ type kept fun l hl => by
    obtain ⟨L, i, hi, full⟩ := (lv_of_f0 curveTower_F0 p _ Q hp ⟨.id _⟩ {p} T type).2 l
    refine ⟨L, full, fun B => ?_⟩
    obtain ⟨W, hW, ho, h1⟩ := mem_nhds_iff.1 (near (B.map ⟨i, i.injective⟩))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    refine ⟨U.toOpenSubgroup, fun e he => ?_⟩
    obtain ⟨τ, hτ⟩ := hW (hU he)
    rw [← hπr]
    exact ProPGrothendieck.MotivicMarkedExtensions.W.tt_dn l hi (fun e => hc.comp (.prodMk_right e)) kept hl B hτ
  rw [← inertia, ← inertia']
  exact curveTower_FN curveTower_F0 p _ Q hp ⟨.id _⟩ k E j π κ hk exact hπ {p} T' Φ type' semilinear hΦ

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
