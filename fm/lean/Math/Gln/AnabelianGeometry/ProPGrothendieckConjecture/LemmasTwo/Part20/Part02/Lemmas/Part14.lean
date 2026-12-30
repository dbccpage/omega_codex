import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Levels

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem markedGroup_levels : DPl := by
  intro p _ R _ _ _ _ _ _ g n a b y hp s pr
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := s.1; omega⟩
  obtain ⟨N, hN⟩ := SO.M.exists_levels_of_curve hp (SO.M.rf_of_markSys_of_proP hp s pr)
  obtain ⟨l, -⟩ := hN N le_rfl
  refine ⟨l.O.toOpenSubgroup, fun B hB => ?_⟩
  have : Finite (R ⧸ B.toSubgroup) := B.toSubgroup.quotient_finite_of_isOpen B.isOpen'
  have fi : B.toSubgroup.index ≠ 0 := (Subgroup.finiteIndex_of_finite_quotient (H := B.toSubgroup)).index_ne_zero
  obtain ⟨P, _, t, u0, w0, lc, ne⟩ := surface_generator_pow_commutator_ne_one l.Y B.toSubgroup.index
  obtain ⟨u1, rfl⟩ := l.sur u0
  obtain ⟨w1, rfl⟩ := l.sur w0
  obtain ⟨i, i0, i1, mi⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi u1.1
  obtain ⟨j, j0, j1, mj⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi w1.1
  let τ : l.O.toSubgroup →* P := t.comp l.q
  have oτ : IsOpen (τ.ker : Set l.O.toSubgroup) := (lc.isOpen_fiber 1).preimage l.con
  refine ⟨⟨τ.ker.map l.O.toSubgroup.subtype, l.O.isOpen'.isOpenMap_subtype_val _ oτ⟩, fun z mz cz => ?_, fun a ma z mz zM => ?_, _, mi, _, mj, fun o => ?_⟩
  · refine ⟨⟨z, hB mz⟩, ?_, rfl⟩
    have : (⟨z, hB mz⟩ : l.O.toSubgroup) ∈ l.q.ker := by
      rw [l.ker]
      obtain ⟨c, f, m⟩ := cz
      exact Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 ⟨_, .inr ⟨c, f, rfl⟩, m⟩
    exact MonoidHom.mem_ker.2 (by rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 this, map_one])
  · obtain ⟨z', hz, rfl⟩ := zM
    exact ⟨⟨a, hB ma⟩ * z' * ⟨a, hB ma⟩⁻¹, (inferInstance : τ.ker.Normal).conj_mem _ hz _, rfl⟩
  · obtain ⟨c, hc, e⟩ := o
    have : c = u1 ^ i * w1 ^ j * (u1 ^ i)⁻¹ * (w1 ^ j)⁻¹ := Subtype.ext (by rw [← Subgroup.subtype_apply, e]; simp)
    subst this
    refine ne i j i0 i1 j0 j1 ?_
    have := MonoidHom.mem_ker.1 hc
    simpa [τ] using this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
