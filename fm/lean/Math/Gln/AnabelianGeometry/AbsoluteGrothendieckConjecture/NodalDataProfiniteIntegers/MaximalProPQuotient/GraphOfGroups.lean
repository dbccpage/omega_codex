import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.MaximalProPQuotient.VertexGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.MaximalProPQuotient.Presentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.Rigidity

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd grd)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem maximal_proP_quotient_graph_of_groups : Cpl_Cut p := by
  intro hCon hp F _ _ _ _ _ _ N F1 _ _ _ _ _ _ q k n S A x hN hq hn hS hP
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨hOk, hnv⟩ := hCon N k n S A x hn hS hP
  have hq' : gr_UP p q := hq
  have hF := proP_of_largest_proL_quotient q hq'
  have hD : ∀ w : Fin (S.r + 1), CompactSpace (A.D w) := fun w => isCompact_iff_compactSpace.1 (hS.1 w).1.isCompact
  choose D1 i1 i2 i3 i4 i5 i6 r hr using fun w : Fin (S.r + 1) => gr_up_ex p (A.D w)
  choose i hi using fun w : Fin (S.r + 1) =>
    exists_factor_through_max_proP_quotient (hr w) hF (q.comp (A.D w).subtype) (hq.1.comp continuous_subtype_val)
  choose α1 β1 d0 hM using fun w : Fin (S.r + 1) =>
    markSys_proP_quotient_vertexGroup hp (hr w) (hS.1 w).2.2.1 (hnv w) (hS.1 w).2.1 (hS.1 w).2.2.2
  let d : ∀ w : Fin (S.r + 1), S.Fa w → A.D w := fun w b => d0 w ((S.ev w).symm b)
  have hU := proP_quotient_universal_property A hq' r (fun w => ⟨(hr w).1, (hr w).2.1⟩) i hi d hS.2.1 hP
  obtain ⟨hinj, g1, α', β', x1, hM1, hG⟩ := (NodalDataConverse.groupProperty_holds₂ p hp k n S D1 _ α1 β1 hOk fun w => ⟨proP_of_largest_proL_quotient _ (hr w), by
    simp only [d, Equiv.symm_apply_apply]
    exact hM w⟩).2 F1 i _ hF hU
  refine ⟨g1, α', β', x1, _, fun b => d _ ⟨b, rfl⟩, hF, hM1, hG,
    MarkedGraphOfGroups.Pt.rig_main p hp F1 g1 n α' β' x1 k _ hF hM1 hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1,
    fun w => ⟨?_, fun j => by rw [NodalDataConverse.imageGraph_flagGenerator_eq]; rfl, fun u hu => ?_⟩,
    fun b => ⟨(d _ ⟨b, rfl⟩).2, (hi _).2 _⟩, fun e => rfl⟩
  · ext f
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := (hr w).2.1 a
      exact ⟨a, a.2, ((hi w).2 a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨r w ⟨a, ha⟩, (hi w).2 _⟩
  · have h1 : q u = 1 ↔ r w ⟨u, hu⟩ = 1 := by
      rw [← map_eq_one_iff (i w) (hinj w), (hi w).2]
      rfl
    rw [h1, (hr w).2.2]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
