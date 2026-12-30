import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BinomialSeries

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsAlgClosed K]

def opS {h : ℕ} (bb cc : Fin h → K) : Fin h → MvPowerSeries (Fin 2) K := fun i => exM (bb i) (cc i) - 1

theorem op_S_hs {h : ℕ} (bb cc : Fin h → K) : MvPowerSeries.HasSubst (opS bb cc) := hasSubst_linearExp_sub_one bb cc

theorem op_subst_one {σ τ : Type} {a : σ → MvPowerSeries τ K} (ha : MvPowerSeries.HasSubst a) :
    MvPowerSeries.subst a (1 : MvPowerSeries σ K) = 1 := by
  rw [← MvPowerSeries.coe_substAlgHom ha (R := K), map_one]

theorem op_th_const {h : ℕ} (v : Fin h → ℤ_[p]) : MvPowerSeries.constantCoeff (th p v) = 1 := by
  simp [th, map_prod, constantCoeff_padicBinomialPow_eq_one]

theorem subst_one_add_X_pow_eq_linearExp (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) {h : ℕ} (bb cc : Fin h → K)
    (j : Fin h) (a : ℤ_[p]) :
    MvPowerSeries.subst (opS bb cc) (MvPowerSeries.map (io.comp (GaussFieldAbelConverse.zc p)) (onePlusXPadicPow p j a)) =
      exM (io (GaussFieldAbelConverse.zc p a) * bb j) (io (GaussFieldAbelConverse.zc p a) * cc j) := by
  have hX : MvPowerSeries.HasSubst (fun _ : Fin 1 => (MvPowerSeries.X j : MvPowerSeries (Fin h) ℤ_[p])) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  unfold onePlusXPadicPow
  rw [MvPowerSeries.map_subst hX, MvPowerSeries.subst_comp_subst_apply (hX.map _) (op_S_hs bb cc)]
  simp only [MvPowerSeries.map_X, MvPowerSeries.subst_X (op_S_hs bb cc)]
  exact binomialSeries_subst_linearExp_sub_one hF io hio a (bb j) (cc j)

theorem op_th (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) {h : ℕ} (bb cc : Fin h → K)
    (v : Fin h → ℤ_[p]) :
    MvPowerSeries.subst (opS bb cc) (MvPowerSeries.map (io.comp (GaussFieldAbelConverse.zc p)) (th p v)) =
      exM (∑ j, io (GaussFieldAbelConverse.zc p (v j)) * bb j) (∑ j, io (GaussFieldAbelConverse.zc p (v j)) * cc j) := by
  rw [← prod_linearExp]
  unfold th
  rw [map_prod, ← MvPowerSeries.coe_substAlgHom (op_S_hs bb cc) (R := K), map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MvPowerSeries.coe_substAlgHom]
  exact subst_one_add_X_pow_eq_linearExp hF io hio bb cc j (v j)

theorem op_A_hs {h : ℕ} (w : Fin h → Fin h → ℤ_[p]) :
    MvPowerSeries.HasSubst (fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (w i)) - 1) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    rw [map_sub, MvPowerSeries.constantCoeff_map, op_th_const]
    simp

theorem op_comp (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) {h : ℕ} (bb cc : Fin h → K)
    (w : Fin h → Fin h → ℤ_[p]) (F : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries.subst (opS bb cc)
      (MvPowerSeries.map io (MvPowerSeries.subst (fun i => MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (w i)) - 1) F)) =
      MvPowerSeries.subst (opS (fun i => ∑ j, io (GaussFieldAbelConverse.zc p (w i j)) * bb j)
        (fun i => ∑ j, io (GaussFieldAbelConverse.zc p (w i j)) * cc j)) (MvPowerSeries.map io F) := by
  rw [MvPowerSeries.map_subst (op_A_hs w),
    MvPowerSeries.subst_comp_subst_apply ((op_A_hs w).map io) (op_S_hs bb cc)]
  congr 1
  funext i
  rw [map_sub, map_one, MvPowerSeries.subst_sub (op_S_hs bb cc), op_subst_one (op_S_hs bb cc),
    MvPowerSeries.map_map, op_th hF io hio]
  rfl

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
