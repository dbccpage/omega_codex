import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ClosedQuotient

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem levelQuotients_step_holds : MarkExponentIsMultiplier := by
  intro p _ M l k v τ c hk hO hc
  have : Pf M.Q := {}
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : Pf l.O.toSubgroup := {}
  let σ : l.O.toSubgroup →ₜ* l.O.toSubgroup := ⟨(k.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun w => (hO w.1).2 w.2, (hk.1.comp continuous_subtype_val).subtype_mk _⟩
  have q : ∀ w, l.q (σ w) = c (l.q w) := fun w => hc w _ rfl
  obtain ⟨h, n, T, w1, w2, w⟩ := IR.exists_marked_surface_group_multiplier M.pro l.O.toSubgroup l.O.isOpen k hk.1 σ (fun _ => rfl) (v : ℤ_[p]) M.mk'
    fun i => ⟨τ i, M.u i (.ofAdd v), ⟨M.u i, (M.lop i).1, (M.lop i).2, rfl⟩, hk.2 i⟩
  exact IR.om_comp_eq_mul_closed_quotient T l.Y l.q l.con l.sur l.ker w1 w2 σ.toMonoidHom σ.continuous c q _ w
end ProPGrothendieck.SO.M
