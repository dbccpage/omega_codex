import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.LinearExponential

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [IsAlgClosed K]

theorem hasSubst_exp_sub_one₂ : MvPowerSeries.HasSubst (fun _ : Fin 1 => (es (1 : K) - 1 : PowerSeries K)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by
    show PowerSeries.constantCoeff _ = 0
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaledExp]
    simp

theorem binomialSeries_subst_exp_sub_one (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) (a : ℤ_[p]) :
    MvPowerSeries.subst (fun _ : Fin 1 => (es (1 : K) - 1 : PowerSeries K))
      (MvPowerSeries.map (io.comp (GaussFieldAbelConverse.zc p)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)) = es (io (GaussFieldAbelConverse.zc p a)) := by
  set β1 : (Fin 1 → ℤ_[p]) → K := fun v => io (GaussFieldAbelConverse.zc p (v 0)) with hβ1
  have hlin : ∀ v, β1 v = ∑ i, io (GaussFieldAbelConverse.zc p (v i)) * β1 (Pi.single i 1) := by
    intro v
    simp [hβ1]
  have h := (hF K io 1 β1 hio hlin).2.2.2.2.2.2.2.2.1 (fun _ => a)
  have hth : th p (fun _ : Fin 1 => a) = padicBinomialSeries₂ (RingHom.id ℤ_[p]) a := by
    simp only [th, Fin.prod_univ_one, onePlusXPadicPow]
    have hX : (fun _ : Fin 1 => (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℤ_[p])) = MvPowerSeries.X := by
      funext i; rw [Subsingleton.elim i 0]
    rw [hX, MvPowerSeries.subst_self]
    rfl
  rw [hth] at h
  have hb : β1 (fun _ => a) = io (GaussFieldAbelConverse.zc p a) := rfl
  rw [hb] at h
  refine Eq.trans ?_ h
  unfold onZ onS
  have h1 : ∀ i : Fin 1, es (β1 (Pi.single i 1)) - 1 = (es (1 : K) - 1 : PowerSeries K) := by
    intro i
    rw [Subsingleton.elim i 0]
    simp [hβ1]
  simp only [h1, MvPowerSeries.map_map]

theorem subst_linearForm_exp_sub_one (b c : K) :
    MvPowerSeries.subst (fun _ : Unit => opL b c) ((es (1 : K) - 1 : PowerSeries K)) = exM b c - 1 := by
  rw [MvPowerSeries.subst_sub (op_L_hs b c), op_phi, one_mul, one_mul]
  congr 1
  rw [← MvPowerSeries.coe_substAlgHom (op_L_hs b c) (R := K), map_one]

theorem binomialSeries_subst_linearExp_sub_one (hF : FunAuxiliaryStatement p) (io : ℂ_[p] →+* K) (hio : ∀ a, ‖io a‖ = ‖a‖) (a : ℤ_[p]) (b c : K) :
    MvPowerSeries.subst (fun _ : Fin 1 => exM b c - 1)
      (MvPowerSeries.map (io.comp (GaussFieldAbelConverse.zc p)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)) =
      exM (io (GaussFieldAbelConverse.zc p a) * b) (io (GaussFieldAbelConverse.zc p a) * c) := by
  have h := MvPowerSeries.subst_comp_subst_apply (R := K) (hasSubst_exp_sub_one₂ (K := K)) (op_L_hs b c)
    (MvPowerSeries.map (io.comp (GaussFieldAbelConverse.zc p)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a))
  simp only [subst_linearForm_exp_sub_one] at h
  rw [← h, binomialSeries_subst_exp_sub_one hF io hio a, op_phi]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
