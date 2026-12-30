import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.SameImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
theorem mv_same (am : UltrametricFieldAmalgamation) (sm : EquidistantAmalgamEq) : OutsideClosureIsMoved := by
  intro p _ E _ _ _ _ _ hp K m hm
  let k0 := algebraicClosure K.topologicalClosure E
  let CC : Subfield E := k0.toSubfield.topologicalClosure
  have cl : IsClosed (CC : Set E) := Subfield.isClosed_topologicalClosure _
  have l0 : k0.toSubfield ≤ CC := Subfield.le_topologicalClosure _
  have l1 : K.topologicalClosure ≤ CC := fun x h => l0 (k0.algebraMap_mem ⟨x, h⟩)
  have l2 : K ≤ CC := K.le_topologicalClosure.trans l1
  have hq : ‖(p : CC)‖ = (p : ℝ)⁻¹ := by rw [← hp]; exact congrArg norm (map_natCast CC.subtype p)
  obtain ⟨w, w0, w1⟩ := ac_small p hq
  have iso : Isometry CC.subtype := isometry_subtype_coe
  haveI : CompleteSpace CC := cl.completeSpace_coe
  haveI : IsUltrametricDist CC := inferInstanceAs (IsUltrametricDist {x : E // x ∈ CC})
  have dr : DenseRange (Subfield.inclusion l0) := (denseRange_inclusion_iff l0).2 fun _ h => h
  letI : NontriviallyNormedField CC := .ofNormNeOne ⟨w, norm_pos_iff.1 w0, w1.ne⟩
  haveI : IsAlgClosed CC := by
    haveI : IsAlgClosed k0.toSubfield := IsAlgClosure.isAlgClosed (K := k0) K.topologicalClosure
    letI := (Subfield.inclusion l0).toAlgebra
    exact IsAlgClosed.of_denseRange (K := k0.toSubfield) dr
  by_cases o : m ∈ CC
  · let K' : Subfield CC := K.topologicalClosure.comap CC.subtype
    have c' : IsClosed (K' : Set CC) := K.isClosed_topologicalClosure.preimage continuous_subtype_val
    have de : Dense {s : CC | IsAlgebraic K' s} := Dense.mono (by
      rintro _ ⟨x, rfl⟩
      exact IsAlgebraic.of_ringHom_of_comp_eq ((CC.subtype.comp K'.subtype).codRestrict K.topologicalClosure fun y => y.2) CC.subtype
        (mem_algebraicClosure_iff.1 x.2) (fun y => ⟨⟨⟨y.1, l1 y.2⟩, y.2⟩, rfl⟩) CC.subtype.injective rfl) dr
    have : ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧ (∀ a ∈ K', σ a = a) ∧ σ ⟨m, o⟩ ≠ ⟨m, o⟩ := by
      by_contra n
      obtain ⟨y, h, e⟩ := AbsoluteGrothendieck.GaussFields.HyodoTheorem.ax_lemma_of_dense_algebraic K' c' hq de ⟨m, o⟩ 0 fun σ a b => by
        rw [norm_le_zero_iff, sub_eq_zero]
        by_contra q
        exact n ⟨σ, a, b, q⟩
      rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at e
      subst e
      exact hm h
    obtain ⟨σ, a, b, n⟩ := this
    obtain ⟨F, _, _, _, _, e, f, he, hf, c⟩ := am CC E E CC.subtype (CC.subtype.comp σ.toRingHom) w w0 w1 iso
      (AddMonoidHomClass.isometry_of_norm _ a)
    refine ⟨F, _, ‹_›, ‹_›, ‹_›, e, f, he, hf, fun x h => ?_, fun q => n ?_⟩
    · have : e x = f (σ ⟨x, l2 h⟩ : CC) := RingHom.congr_fun c ⟨x, l2 h⟩
      rw [this, b ⟨x, l2 h⟩ (K.le_topologicalClosure h)]
    · have : e m = f (σ ⟨m, o⟩ : CC) := RingHom.congr_fun c ⟨m, o⟩
      exact Subtype.ext (f.injective (this.symm.trans q))
  · obtain ⟨ε, e0, hb⟩ := Metric.isOpen_iff.1 cl.isOpen_compl m o
    obtain ⟨c, c0, c1⟩ := norm_between (ac_small p hp) le_rfl e0
    obtain ⟨F, _, _, _, _, e, f, he, hf, q, r⟩ := sm CC E E CC.subtype CC.subtype w m (m + c) w0 w1 iso iso fun a => by
      have : ‖c‖ < ‖m - CC.subtype a‖ := c1.trans_le (not_lt.1 fun u => hb (mem_ball_iff_norm'.2 u) a.2)
      rw [add_sub_right_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
    refine ⟨F, _, ‹_›, ‹_›, ‹_›, e, f, he, hf, fun x h => RingHom.congr_fun q ⟨x, l2 h⟩, fun u => ?_⟩
    have := f.injective (u.symm.trans r)
    exact norm_pos_iff.1 c0 (by simpa using this)
theorem mv_holds (am : UltrametricFieldAmalgamation) : OutsideClosureIsMoved := mv_same am (same_of am)
end ProPGrothendieck.SurfaceActionLimitTower.A
