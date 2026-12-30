import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.ActionInversion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.W71.Sn MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

theorem onPlane_eq_subst₂_atEveryPrime (f : padicComplexPowerSeries p M.h) : s.onP f = opPsi (subst
    (opS (fun i => s.β (Pi.single i 1)) (fun i => s.γ (Pi.single i 1))) (MvPowerSeries.map s.G.io f)) :=
  toPl_eq_opPsi _
variable {s} {H : Subgroup s.Γ}

theorem op_iwasawaToPlane_th_atEveryPrime (b : s.BaseProperties₂ H) (a : M.B) : s.iwasawaToPlane (th p a) = ex (s.β a) (s.γ a) := by
  rw [SrcAtEveryPrime.iwasawaToPlane, onPlane_eq_subst₂_atEveryPrime, MvPowerSeries.map_map, op_th b.hFun s.G.io s.G.io_norm, toPlane_linearExp, ← b.β_lin, ← b.γ_lin]

theorem onPlane_subst_groupLike_sub_one_atEveryPrime (b : s.BaseProperties₂ H) (w : Fin M.h → M.B) (F : padicComplexPowerSeries p M.h) :
    s.onP (subst (fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (w i)) - 1) F) =
      opPsi (subst (opS (fun i => s.β (w i)) (fun i => s.γ (w i))) (MvPowerSeries.map s.G.io F)) := by
  rw [onPlane_eq_subst₂_atEveryPrime, op_comp b.hFun s.G.io s.G.io_norm]
  simp only [← b.β_lin, ← b.γ_lin]

theorem op_neg_atEveryPrime (b : s.BaseProperties₂ H) (a : M.B) : s.β (-a) = -s.β a ∧ s.γ (-a) = -s.γ a := by
  rw [b.β_lin (-a), b.β_lin a, b.γ_lin (-a), b.γ_lin a]
  simp

theorem onPlane_inversion₂_atEveryPrime (b : s.BaseProperties₂ H) (f : padicComplexPowerSeries p M.h) : s.onP (groupInversionSubst p f) = io2 (s.onP f) := by
  rw [groupInversionSubst, onPlane_subst_groupLike_sub_one_atEveryPrime b, onPlane_eq_subst₂_atEveryPrime, planeInversion_toPlane, op_rescale_subst _ (op_S_const _ _)]
  congr 2
  funext i
  simp only [opS, map_sub, map_one, rescale_linearExp, (op_neg_atEveryPrime b _).1, (op_neg_atEveryPrime b _).2, neg_one_mul]

theorem op_mat_atEveryPrime (σ : s.Γ) (i : Fin M.h) : openActionMatrixEntry p s.act (s.O.res σ) i = s.actB σ (Pi.single i 1) := by
  funext j
  have h := congrFun (s.actB_eq σ (Pi.single i 1)) j
  rw [toV_single_one₂] at h
  have h1 : ‖s.act (s.O.res σ) (Pi.single i 1) j‖ ≤ 1 := by
    rw [← h]
    exact (s.actB σ (Pi.single i 1) j).2
  exact (dif_pos h1).trans (Subtype.ext h.symm)

theorem op_a2_atEveryPrime (b : s.BaseProperties₂ H) (σ : s.Γ) (f : padicComplexPowerSeries p M.h) : s.a2 σ (s.onP f) =
    opPsi (subst (opS (fun i => s.β (s.actB σ (Pi.single i 1))) (fun i => s.γ (s.actB σ (Pi.single i 1))))
      (MvPowerSeries.map (MulSemiringAction.toRingHom s.Γ s.G.CC σ) (MvPowerSeries.map s.G.io f))) := by
  rw [onPlane_eq_subst₂_atEveryPrime, SrcAtEveryPrime.a2, op_a2_psi, map_subst (op_S_hs _ _), op_rescale_subst]
  · congr 2
    funext i
    simp [opS, rescale_linearExp, map_linearExp, b.β_act, b.γ_act]
  · intro i
    rw [constantCoeff_map, op_S_const, map_zero]

theorem onPlane_action₂_atEveryPrime (b : s.BaseProperties₂ H) (σ : s.Γ) (f : padicComplexPowerSeries p M.h) :
    s.onP (semilinearSeriesAction₂ p s.act (s.O.res σ) f) = s.a2 σ (s.onP f) := by
  have hι : (rankOneBaseCp p).ι = GaussFieldAbelConverse.zc p := RingHom.ext fun a => GaussFieldAbelConverse.Ch.rankOneBaseCp_iota a
  have h1 : (fun i : Fin M.h => MvPowerSeries.map (rankOneBaseCp p).ι
      ((∏ j, onePlusXPadicPow p j (openActionMatrixEntry p s.act (s.O.res σ) i j)) - 1)) =
      fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.actB σ (Pi.single i 1))) - 1 := by
    funext i
    rw [hι, map_sub, map_one, op_mat_atEveryPrime]
    rfl
  rw [semilinearSeriesAction₂, h1, op_a2_atEveryPrime b]
  refine (onPlane_subst_groupLike_sub_one_atEveryPrime b (fun i => s.actB σ (Pi.single i 1)) _).trans ?_
  congr 2
  ext I
  show s.G.io (s.O.res σ • coeff I f) = σ • s.G.io (coeff I f)
  rw [← s.io_eq, s.O.io_equiv]

theorem op_sub_atEveryPrime (b : s.BaseProperties₂ H) (σ : s.Γ) (f : padicIntMvPowerSeries p M.h) :
    s.iwasawaToPlane (openActionSubst p s.act (s.O.res σ) f) = s.a2 σ (s.iwasawaToPlane f) := by
  have h1 : (fun i : Fin M.h => (∏ j, onePlusXPadicPow p j (openActionMatrixEntry p s.act (s.O.res σ) i j)) - 1) =
      fun i => th p (s.actB σ (Pi.single i 1)) - 1 := by
    funext i
    rw [op_mat_atEveryPrime]
    rfl
  have hs : HasSubst (fun i : Fin M.h => th p (s.actB σ (Pi.single i 1)) - 1) :=
    hasSubst_of_constantCoeff_zero fun i => by rw [map_sub, op_th_const, map_one, sub_self]
  rw [SrcAtEveryPrime.iwasawaToPlane, SrcAtEveryPrime.iwasawaToPlane, openActionSubst, h1, map_subst hs]
  simp only [map_sub, map_one]
  rw [onPlane_subst_groupLike_sub_one_atEveryPrime b, op_a2_atEveryPrime b]
  congr 2
  ext I
  simp only [coeff_map, MulSemiringAction.toRingHom_apply, b.padicIntFixed₂]

end

end AbsoluteGrothendieck.ConstantClassPlane.Onp
