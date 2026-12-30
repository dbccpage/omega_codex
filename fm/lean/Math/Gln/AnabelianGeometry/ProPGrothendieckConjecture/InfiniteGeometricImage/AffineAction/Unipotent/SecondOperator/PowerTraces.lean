import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.GenericPointData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.OperatorMatrix

namespace ProPGrothendieck.SO.A.U
open Matrix ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.HyperbolicCurves (lw)
theorem moment_add_pow_eq_trace_pow {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U : Subgroup Y.Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* IR.SurfacePowerSeriesRing p h} (u : IR.IsUniversalSurfaceCharacter z χ) (K : cocyclePointHypotheses p G z) {θ : MulAut Y.Q →₀ ℂ_[p]} (m : ∀ k ∈ θ.support, k ∈ G)
    {x : Y.Q → ℂ_[p]} {a : Y.Q → Polynomial ℂ_[p]} {A} (rA : t4R x a (1 : U →* ℂ_[p]) z (lw θ) A) (e : ℂ_[p]) (j : ℕ) : tj θ e j (1 : U →* ℂ_[p]) + e ^ j = (c0 (of (A ∘ z)) ^ j).trace := by
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  obtain ⟨F, f⟩ := exists_evaluation_universalCharacter (ub_of_uv pp u)
  refine eq_sub_iff_add_eq.1 (Eq.trans (by rw [one_pow, one_mul]) (pow_mul_tj_eq_trace_pow_sub Y.odd pp u (f 1 continuous_const).1 (MonoidHom.ext fun y => ((f 1 continuous_const).2 y).symm) (e := e) one_ne_zero
    ⟨fun c o => ?_, fun w => by simp [SurfaceGroupOuterActions.mu], fun _ => (one_mul _).symm⟩ j))
  have := logCombination_mem_of_finiteOrderCharacter K.1 K.2.1 (ψ := 1) (IsLocallyConstant.const 1) m (ad_ex K.2.1 o)
  exact ⟨lw θ (Function.extend Subtype.val c 0) ∘ Subtype.val, Submodule.subset_span ⟨this.1.comp continuous_subtype_val, this.2.2⟩, funext fun y => (em (y ∈ U)).elim (fun w => (ad_e1 (_ ∘ Subtype.val) ⟨y, w⟩).symm)
    fun w => (this.2.1 y w).trans (ad_e0 _ w).symm, funext fun i => (congrFun (one_smul ℂ_[p] _) i).trans ((rA (z i)).2.1 c o)⟩
end ProPGrothendieck.SO.A.U
