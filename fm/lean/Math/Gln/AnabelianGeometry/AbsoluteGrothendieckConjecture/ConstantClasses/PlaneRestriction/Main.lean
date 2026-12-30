import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.ActionInversion

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

theorem onPlane_eq_toPlane_apply (f : padicComplexPowerSeries p M.h) :
    s.onP f = opPsi (opJ s.G.io (fun i => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1)) f) := by
  rw [onPlane_eq_subst₂, op_J_apply]

theorem restrictYZero_onPlane (f : padicComplexPowerSeries p M.h) : restrictYZero (s.onP f) = onS s.G.io s.β f := by
  rw [onPlane_eq_subst₂, restrictYZero_toPlane_subst (op_S_const _ _), onS]
  congr 1
  funext i
  rw [opS, map_sub, map_sub, map_one, map_one, toPlane_linearExp, restrictYZero_planeExp₂]

theorem op_E {t u} (hL : isLogHodgeTateDecomposition p M.d M.e s.c s.up t u) (f : padicComplexPowerSeries p M.h) :
    s.onP (senDerivation₂ p M.d M.e s.c t f) = PlaneEulerOperator (s.onP f) := by
  rw [onPlane_eq_toPlane_apply, onPlane_eq_toPlane_apply, planeEulerOperator_toPlane]
  congr 1
  refine op_J_E s.G.io (t := fun j => s.G.θ (Fin.castAdd M.e j))
    (t' := fun l => s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l)) s.ht
    (fun i => ?_) (fun i => ?_) hL f
  · rw [Src.β, beta, toV_single_one₂]
  · rw [Src.γ, toV_single_one₂]

theorem op_deg (k : ℕ) (f : padicComplexPowerSeries p M.h) (hf : ∀ I, multiIndexTotalDegree I ≤ k → coeff I f = 0) : Deg k (s.onP f) := by
  intro i j hij
  rw [onPlane_eq_subst₂, op_co_psi]
  refine op_subst_ord (op_S_const _ _) k (fun I hI => ?_) _ ?_
  · rw [coeff_map, hf I hI, map_zero]
  · rwa [map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem op_const (f : padicComplexPowerSeries p M.h) : co (s.onP f) 0 0 = s.G.io (constantCoeff f) := by
  rw [onPlane_eq_toPlane_apply, op_co_psi, Finsupp.single_zero, Finsupp.single_zero, add_zero, coeff_zero_eq_constantCoeff_apply,
    op_J_const]

theorem op_main (p : ℕ) [Fact p.Prime] : Onp_Cut p := by
  intro X M z s H b
  refine ⟨⟨opPsi.comp (opJ s.G.io (fun i => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1))),
    fun f => (onPlane_eq_toPlane_apply s f).symm, fun a => ?_⟩, op_iwasawaToPlane_th b, restrictYZero_onPlane s, onPlane_inversion₂ b,
    fun _ _ hL f => op_E s hL f, onPlane_action₂ b, op_sub b, op_deg s, op_const s⟩
  rw [RingHom.comp_apply, op_J_C, op_psi_C]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
