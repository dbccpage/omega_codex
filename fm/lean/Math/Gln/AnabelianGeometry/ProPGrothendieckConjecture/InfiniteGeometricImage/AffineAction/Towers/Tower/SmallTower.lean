import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SmallTowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

namespace ProPGrothendieck.SO.A.B
theorem existsSmallTowerNoFixedClass_of (fr : AffineActionFrame) (tx : RootTowerProperties) (dm : D.NoFixedClassOnDeepTowers₂) : ExistsSmallTowerNoFixedClass := by
  intro p _ Y τ s q u a b c d k bk W'
  obtain ⟨t1, t2, -, t4, t5⟩ := tx p Y τ s q u a b c d k bk
  obtain ⟨-, f1, f2, -⟩ := fr p Y τ s q u a b c d
  obtain ⟨U, cU, l, hl, l0⟩ := bk.2.2.1
  obtain ⟨W, cW, h⟩ := dm p Y _ _ U l t1 c f1 f2 t2 t4 cU hl l0 t5
  obtain ⟨O, cO, le⟩ := C.exists_Cr_subset_of_isOpen Y (W'.isOpen.inter cW.1) ⟨W'.one_mem, W.one_mem⟩
  exact ⟨O, fun _ m => (le m).1, cO.1, h O (fun _ m => (le m).2) cO⟩
end ProPGrothendieck.SO.A.B
