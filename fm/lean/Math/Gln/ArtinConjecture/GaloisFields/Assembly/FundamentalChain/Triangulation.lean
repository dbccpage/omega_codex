import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.TruncationTriangulation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.SmallTriangulationOrientation
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit

theorem tJoin_holds : ArtinGalois.SmallTriangulationOrientation.TriangulationOfGeometricCombinatorial := by
  unfold ArtinGalois.SmallTriangulationOrientation.TriangulationOfGeometricCombinatorial
  intro hg hc ho
  unfold TriangJ Triang
  intro hT K _ _ N X o hS
  obtain ⟨c₀, h0, H⟩ := hg hT K N X o hS
  refine ⟨c₀, h0, fun c hc0 hcc => ?_⟩
  obtain ⟨T, R, hd⟩ := H c hc0 hcc
  exact hc ho K N X o c T R hS hc0 hd

end ArtinGalois.SmallTriangulationOrientation
