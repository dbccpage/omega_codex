import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.FundamentalGroupExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.TreeConnected
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.GraphOfGroups.EdgeGroups

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem graphOfImages_good {k : ℕ} {S : NodalGraphShape k 0} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
    [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
    [∀ v : Fin (S.r + 1), CompactSpace (D v)] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
    {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}
    (hS : IsStableConnectedLegless S) (hV : ProPVertexGroupsMarked p y α β) (hP : ProP p F) (hU : IsProPFundamentalGroup p y i t) (hi : ∀ v, Function.Injective (i v)) :
    (grd y α β i t).gr.Str p (nl F) ∧ (grd y α β i t).gr.Conn p ∧ (grd y α β i t).gr.Pres p ∧
      (grd y α β i t).gr.IsMarkedGraph p (nl F) := by
  have hpres : (grd y α β i t).gr.Pres p := by
    intro P _ _ hp φ s hφ hc
    obtain ⟨a, ⟨a1, a2, a3, a4⟩, hu⟩ := hU.2.2 P hp (fun v => (φ v).comp (i v).rangeRestrict) s
      (fun v => (hφ v).comp_continuous ((hU.1 v).subtype_mk _)) hc
    refine ⟨a, ⟨a1, a2, ?_, a4⟩, fun b hb => hu b ⟨hb.1, hb.2.1, fun v d => hb.2.2.1 v ⟨_, d, rfl⟩, hb.2.2.2⟩⟩
    rintro v ⟨_, d, rfl⟩
    exact a3 v d
  refine ⟨⟨fun v => ⟨?_, ?_, fun j => ⟨1, one_mem _, ?_⟩⟩, hU.2.1, fun j => j.elim0⟩, ?_, hpres,
    ⟨fun _ => 1, fun v j => ⟨1, one_mem _, ?_⟩⟩, fun j => j.elim0⟩
  · exact (isCompact_range (hU.1 v)).isClosed
  · exact marked_system_map_homeomorphic_iso (MonoidHom.ofInjective (hi v)) (continuous_ofInjective_vertex (hU.1 v) (hi v)) (continuous_ofInjective_vertex_symm (hU.1 v) (hi v)) (hV v).2
  · rw [one_mul, inv_one, mul_one]
    exact congrArg Cyc (imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _).symm
  · exact fun b h1 h2 h3 => eq_of_invariant_on_tree_of_images hS hP hU b h1 (fun v f d => h2 v f _ ⟨d, rfl⟩) h3
  · rw [inv_one, one_mul, mul_one]
    obtain ⟨c, hc⟩ := exists_padicPower hP ((grd y α β i t).y (S.ev v j).1) 1
    have := padicPower_one_self hc
    rw [imageGraph_flagGenerator_eq] at this
    rw [show (grd y α β i t).gr.y ((grd y α β i t).gr.ev v j).1 = _ from imageGraph_flagGenerator_eq (α := α) (β := β) (t := t) v _]
    exact this

theorem leglessGraphFundamentalGroup_of_injective (hT : Typ_Cut p) (hI : Inj_Cut p) : LeglessGraphFundamentalGroup p := by
  intro hp k S D _ _ _ _ _ _ y α β hS hV
  refine ⟨exists_proP_fundamentalGroup S D y hS, fun F _ _ _ _ _ _ i t hP hU => ?_⟩
  obtain ⟨g, a, b, hM, hcnt⟩ := hT hp k S D y α β F i t hS hV hP hU
  have hi := hI hp k S D y α β F i t g a b hS hV hP hU hM hcnt
  obtain ⟨a1, a2, a3, a4⟩ := graphOfImages_good hS hV hP hU hi
  exact ⟨hi, g, a, b, hM, a1, edgeGroups_maximal_nonconjugate hp _ hP a1 a2 a3, a2, hcnt, a3, a4⟩

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
