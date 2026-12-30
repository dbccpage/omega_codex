import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.ActionInversion

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem onPlane_eq_toPlane_apply_atEveryPrime (f : padicComplexPowerSeries p M.h) :
    s.onP f = opPsi (opJ s.G.io (fun i => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1)) f) := by
  rw [onPlane_eq_subst₂_atEveryPrime, op_J_apply]

theorem restrictYZero_onPlane_atEveryPrime (f : padicComplexPowerSeries p M.h) : restrictYZero (s.onP f) = onS s.G.io s.β f := by
  rw [onPlane_eq_subst₂_atEveryPrime, restrictYZero_toPlane_subst (op_S_const _ _), onS]
  congr 1
  funext i
  rw [opS, map_sub, map_sub, map_one, map_one, toPlane_linearExp, restrictYZero_planeExp₂]

theorem op_E_atEveryPrime {t u} (hL : isLogHodgeTateDecomposition p M.d M.e s.c s.up t u) (f : padicComplexPowerSeries p M.h) :
    s.onP (senDerivation₂ p M.d M.e s.c t f) = PlaneEulerOperator (s.onP f) := by
  rw [onPlane_eq_toPlane_apply_atEveryPrime, onPlane_eq_toPlane_apply_atEveryPrime, planeEulerOperator_toPlane]
  congr 1
  refine op_J_E s.G.io (t := fun j => s.G.θ (Fin.castAdd M.e j))
    (t' := fun l => s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l)) s.ht
    (fun i => ?_) (fun i => ?_) hL f
  · rw [SrcAtEveryPrime.β, beta, toV_single_one₂]
  · rw [SrcAtEveryPrime.γ, toV_single_one₂]

theorem op_deg_atEveryPrime (k : ℕ) (f : padicComplexPowerSeries p M.h) (hf : ∀ I, multiIndexTotalDegree I ≤ k → coeff I f = 0) : Deg k (s.onP f) := by
  intro i j hij
  rw [onPlane_eq_subst₂_atEveryPrime, op_co_psi]
  refine op_subst_ord (op_S_const _ _) k (fun I hI => ?_) _ ?_
  · rw [coeff_map, hf I hI, map_zero]
  · rwa [map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem op_const_atEveryPrime (f : padicComplexPowerSeries p M.h) : co (s.onP f) 0 0 = s.G.io (constantCoeff f) := by
  rw [onPlane_eq_toPlane_apply_atEveryPrime, op_co_psi, Finsupp.single_zero, Finsupp.single_zero, add_zero, coeff_zero_eq_constantCoeff_apply,
    op_J_const]

theorem op_main_atEveryPrime (p : ℕ) [Fact p.Prime] : Onp_Cut_atEveryPrime p := by
  intro X M z s H b
  refine ⟨⟨opPsi.comp (opJ s.G.io (fun i => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1))),
    fun f => (onPlane_eq_toPlane_apply_atEveryPrime s f).symm, fun a => ?_⟩, op_iwasawaToPlane_th_atEveryPrime b, restrictYZero_onPlane_atEveryPrime s, onPlane_inversion₂_atEveryPrime b,
    fun _ _ hL f => op_E_atEveryPrime s hL f, onPlane_action₂_atEveryPrime b, op_sub_atEveryPrime b, op_deg_atEveryPrime s, op_const_atEveryPrime s⟩
  rw [RingHom.comp_apply, op_J_C, op_psi_C]

end

end AbsoluteGrothendieck.ConstantClassPlane.Onp
