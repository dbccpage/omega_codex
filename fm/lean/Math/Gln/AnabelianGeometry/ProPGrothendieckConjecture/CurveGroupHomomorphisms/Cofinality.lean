import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem cof_cl (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω] (h : Algebra.IsAlgebraic M Ω) : IsAlgClosure M Ω :=
  ⟨inferInstance, h⟩
theorem cof_of (F : InF) (hb : CurvesBelowTowersStatements.CurveTowerComparison) (hr : CurvesBelowTowersStatements.QuotientHasTower) (hv : LevelHasCompletedGroup) (hw : NonabelianTowerGenusGrowth) : allCurveTowerCofinalLevels := by
  intro p _ G _ _ _ _ _ _ K Ω _ _ _ _ _ L C h _ _ hC hQ
  refine ⟨(hr p K Ω L C hC G h hQ).1, fun hp hι hk hx T e hT N hN => ?_⟩
  obtain ⟨⟨n, hn⟩, ha, -, -, ψ, S, c1, -, hψ, -, hS⟩ := hb p K Ω L C hC
  have := cof_cl _ Ω ha
  have hG : CurveSurfaceGroup.Grp p S (h.comp ψ.toMonoidHom) :=
    ⟨hQ.1.comp c1, hQ.2.1.comp ψ.surjective, fun γ => by rw [← hS, ← hk]; rfl⟩
  have hR : isFieldOfKernel (h.comp ψ.toMonoidHom) T e := by
    refine ⟨fun x => (hT.1 x).trans ⟨fun H s hs => (hψ s x).symm.trans (H _ hs), fun H s hs => ?_⟩, fun s z => ?_⟩
    · obtain ⟨γ, rfl⟩ := ψ.surjective s
      exact (hψ γ x).trans (H γ hs)
    · exact (hT.2 (ψ s) z).trans (hψ s _)
  obtain ⟨V0, m, o0, hm, g0⟩ := hw p _ (CurvesBelowTowersStatements.GeometricFunctionField L) Ω G S _ n hn hp hι hG hx T e hR
  obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (G := G) (W := (N ⊓ V0 : Subgroup G))
    ⟨Subgroup.isClosed_of_isOpen _ (hN.inter o0), hN.inter o0⟩ (N ⊓ V0).one_mem
  obtain ⟨A1, A2, -⟩ := F.ga _ G T
  obtain ⟨⟨m', g1⟩, -⟩ := A2 V.toSubgroup V.isOpen
  have hle : fx _ T.af V0 ≤ fx (algebraicClosure K Ω) T.af V.toSubgroup := fun z hz =>
    (A1 _ z).2 fun d hd => (A1 _ z).1 hz d (hV hd).2
  have hne : (inclusion hle).fieldRange ≠ ⊥ := by
    intro hb
    obtain ⟨_, _, _, -⟩ := g0
    have hx : inclusion hle (algebraMap (RatFunc (algebraicClosure K Ω)) _ RatFunc.X) ∈ (⊥ : IntermediateField (algebraicClosure K Ω) _) := by
      rw [← hb]; exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := mem_bot.1 hx
    rw [← (inclusion hle).commutes, IsScalarTower.algebraMap_apply _ (RatFunc (algebraicClosure K Ω))] at hc
    have h1 := inclusion_injective hle hc
    have h2 := RingHom.injective _ h1
    exact RatFunc.transcendental_X (K := algebraicClosure K Ω) (h2 ▸ isAlgebraic_algebraMap c)
  obtain ⟨m2, l2, g2, -⟩ := (F.gn _ _ _ m' g1).2 (inclusion hle) hne
  have e2 : m2 = m := ((F.gn _ _ _ m g0).1 (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) m2).1 g2
  exact ⟨V.toSubgroup, fun d hd => (hV hd).1, V.isOpen, V.isNormal', hv p _ (CurvesBelowTowersStatements.GeometricFunctionField L) Ω G S _ n hn hp hι hG T e _ m' hR V.isOpen
    V.isNormal' (by omega) g1⟩
end ProPGrothendieck
