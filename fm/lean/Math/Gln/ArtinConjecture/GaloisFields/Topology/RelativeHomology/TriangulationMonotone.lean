import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.TopDegree
import Gln.ArtinConjecture.GaloisFields.Topology.TruncationTriangulation.Main
import Gln.ArtinConjecture.GaloisFields.Topology.FanTriangulation.Main
import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.Main
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.Main
import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.GenericOrderedFan
import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.ProperActionOnRays
import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.Main
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.CompactTruncation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeDegree
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.RelativeCycleDegree ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem boundaryCondition_mono (X : Setup K N) {c' c : ℝ} (hcc : c' ≤ c) {s : Finset X.Z} (h : X.Bdc c' s) : X.Bdc c s := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := h
  exact ⟨a, ha, v, hv, hl, fun y hy' => lt_of_lt_of_le (hy y hy') hcc⟩

theorem short_mono (X : Setup K N) {c' c : ℝ} (hcc : c' ≤ c) {z : X.Z} (h : X.Short c' z) : X.Short c z := by
  obtain ⟨v, hv, hl, h⟩ := h
  exact ⟨v, hv, hl, lt_of_lt_of_le h hcc⟩

theorem triData_mono (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {c' c : ℝ} (hcc : c' ≤ c)
    {T : Set (Fin (Fintype.card X.ι) → X.Z)} {R : Finset (Fin (Fintype.card X.ι) → X.Z)}
    (h : ArtinGalois.SmallTriangulationOrientation.TriData X o c' T R) : ArtinGalois.SmallTriangulationOrientation.TriData X o c T R := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, ?_, ?_⟩
  · exact fun e σ hσ k g hb => h9 e σ hσ k g (fun hb' => hb (boundaryCondition_mono X hcc hb'))
  · filter_upwards [h11] with z hz h1' h2'
    exact hz h1' (fun hs => h2' (short_mono X hcc hs))
  · exact fun e τ hb => h12 e τ (fun hb' => hb (boundaryCondition_mono X hcc hb'))

theorem triAll_of_geo (hG : ArtinGalois.SmallTriangulationOrientation.Geo) : TriAll := by
  intro K _ _ N X o c hS hc hc'
  obtain ⟨c₀, hc₀, h⟩ := hG ArtinGalois.FundamentalChainSplit.truncCpt_holds K N X o hS
  obtain ⟨T, R, hT⟩ := h (min c (c₀ / 2)) (lt_min hc (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  exact ⟨T, R, triData_mono X o (min_le_left _ _) hT⟩

theorem geo_of_polyhedralFan (hK : ArtinGalois.TFan.PFanRays) : ArtinGalois.SmallTriangulationOrientation.Geo :=
  ArtinGalois.NeighbourhoodTriangulation.geometryOfNeighbourhoodTriang_holds (ArtinGalois.LoewnerFineOrderedFan.triangulation_of_orderedFan_holds (ArtinGalois.FineOrderedFan.componentFan_holds
    (ArtinGalois.OpenConeFanExistence.cFanJ2_holds (ArtinGalois.OrderedFanSubdivision.oFanGenJ_holds hK ArtinGalois.OrderedFanSubdivision.ordSub_holds) ArtinGalois.OpenConeFanExistence.stabRaysProper_holds)))

theorem triAll_of_polyhedralFan (hK : ArtinGalois.TFan.PFanRays) : TriAll := triAll_of_geo (geo_of_polyhedralFan hK)

end ArtinGaloisProofs.RelativeDegree
