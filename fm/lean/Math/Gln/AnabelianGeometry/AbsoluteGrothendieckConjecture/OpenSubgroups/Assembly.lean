import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Top
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem schreierFreeProP_of_freeIndexP_assembly (hCH : OpenSubgroupIndexPInduction p) (hFS : FreeStep_Cut p) : SchreierFreeProP p := by
  intro F _ _ _ _ _ _ hP hPicZeroTorsionFree V hV
  exact hCH F hP (fun U => IsFreeProP p U) hPicZeroTorsionFree (fun U U' hU hPr hI => hFS F U U' hU hI hPr) V hV

theorem schreierSurfaceProP_of_surface_step (hCH : OpenSubgroupIndexPInduction p) (hSS : SurfStep_Cut p) : SchreierSurfaceProP p := by
  intro F _ _ _ _ _ _ hP hS V hV
  refine hCH F hP (fun U => Surf p U) hS ?_ V hV
  rintro U U' hU ⟨g, a, b, hab⟩ hI
  obtain ⟨g', a', b', h', -⟩ := hSS F U U' g a b hU hI hab
  exact ⟨g', a', b', h'⟩

theorem freeProPTraceVanishing_of_schreier (hMF : FreeOpenSubgroupsTraceVanishing p) (hSch : SchreierFreeProP p) : FreeProPTraceVanishing p := by
  intro F _ _ _ _ _ _ φ E m hCore hPicZeroTorsionFree
  exact hMF F φ E m hCore (fun V hV => hSch F hCore.2.1 hPicZeroTorsionFree V hV)

theorem surfaceProPTraceVanishing_of_proP (hM : ProPTraceVanishing p) (hH2 : H2ConditionOpenSubgroup p) : SurfaceProPTraceVanishing p := by
  intro F _ _ _ _ _ _ φ E m hCore hS
  obtain ⟨g, a, b, hab, hom⟩ := hS
  exact hM F φ E m hCore
    (fun V hV => Or.inl (hH2 F φ E m g a b hCore.2.1 hCore.1 hCore.2.2.1 hab hom V hV))

theorem existsCompleteCurveInstance_of_schreierFreeProP (hEx : FreeProPGroupExists p) (hSch : SchreierFreeProP p) (hPH : GeneratorPowerAutExists p) (hKI : GeneratorPowerAutSemisimple p) :
    ExistsCompleteCurveInstance p := by
  intro a b ha hab
  obtain ⟨F, _, _, _, _, _, _, x, hP, hx⟩ := hEx 2
  obtain ⟨φ, E, hxy, hc, hpro, hE, hE1, N, hN, hNo, hNZ⟩ := hPH F x a b hP hx ha hab
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, x, φ, E, hP, hx, hxy.1, hxy.2, hE1,
    ⟨hc, hP, hE, hpro, hKI F x a b φ E hP hx hxy hc hpro hE hE1⟩, ?_, N, hN, hNo, hNZ⟩
  exact hSch F hP ⟨2, x, hx⟩

theorem dualityInstanceExists_of_commutatorClosure₂ (hEx : FreeProPGroupExists p) (hPD : AbsoluteGrothendieck.DualityKoszulLatticeNorm.CommutatorPoincareDualityInstance p) : PoincareDualityInstanceExists p := by
  obtain ⟨F, _, _, _, _, _, _, x, hP, hx⟩ := hEx 2
  exact ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, x, hP, hx, hPD F x hP hx⟩

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Top
