import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneRestriction.GroupLikeImage

namespace AbsoluteGrothendieck.ConstantClassPlane.Onp
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem op_e2 (e : Fin 2 →₀ ℕ) : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext k; fin_cases k <;> simp

theorem op_coeff_rescale2 (a : Fin 2 → K) (G : MvPowerSeries (Fin 2) K) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.rescale a G) = a 0 ^ e 0 * a 1 ^ e 1 * MvPowerSeries.coeff e G := by
  rw [MvPowerSeries.coeff_rescale, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]

theorem op_rescale_subst {h : ℕ} (r : Fin 2 → K) {a : Fin h → MvPowerSeries (Fin 2) K}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (F : MvPowerSeries (Fin h) K) :
    MvPowerSeries.rescale r (MvPowerSeries.subst a F) =
      MvPowerSeries.subst (fun i => MvPowerSeries.rescale r (a i)) F := by
  refine ringHom_subst_comm_of_coeff_selection (MvPowerSeries.rescale r) (fun e => ⟨e, r 0 ^ e 0 * r 1 ^ e 1, fun G => op_coeff_rescale2 r G e⟩)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_) F
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, op_coeff_rescale2,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha i, mul_zero]

theorem rescale_linearExp (r : Fin 2 → K) (b c : K) : MvPowerSeries.rescale r (exM b c) = exM (r 0 * b) (r 1 * c) := by
  ext e
  rw [op_coeff_rescale2, coeff_linearExp, coeff_linearExp, mul_pow, mul_pow]
  ring

theorem map_linearExp (σ : K →+* K) (b c : K) : MvPowerSeries.map σ (exM b c) = exM (σ b) (σ c) := by
  ext e
  rw [MvPowerSeries.coeff_map, coeff_linearExp, coeff_linearExp]
  simp [map_div₀]

theorem planeInversion_toPlane (G : MvPowerSeries (Fin 2) K) :
    io2 (opPsi G) = opPsi (MvPowerSeries.rescale (fun _ => -1) G) := by
  ext i j
  rw [show PowerSeries.coeff j (PowerSeries.coeff i (opPsi (MvPowerSeries.rescale (fun _ => (-1 : K)) G))) =
    co (opPsi (MvPowerSeries.rescale (fun _ => (-1 : K)) G)) i j from rfl, op_co_psi, op_coeff_rescale2]
  simp only [io2, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rw [show ((-1 : PowerSeries K)) ^ i = PowerSeries.C ((-1 : K) ^ i) by simp, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    show PowerSeries.coeff j (PowerSeries.coeff i (opPsi G)) = co (opPsi G) i j from rfl, op_co_psi]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  simp
  ring

theorem op_a2_psi (σ : K →+* K) (c : K) (G : MvPowerSeries (Fin 2) K) :
    coeffMapRescale σ c (opPsi G) = opPsi (MvPowerSeries.rescale ![c, 1] (MvPowerSeries.map σ G)) := by
  ext i j
  rw [show PowerSeries.coeff j (PowerSeries.coeff i (opPsi (MvPowerSeries.rescale ![c, 1] (MvPowerSeries.map σ G)))) =
    co (opPsi (MvPowerSeries.rescale ![c, 1] (MvPowerSeries.map σ G))) i j from rfl, op_co_psi, op_coeff_rescale2,
    MvPowerSeries.coeff_map]
  simp only [coeffMapRescale, RingHom.coe_comp, Function.comp_apply, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    show PowerSeries.coeff j (PowerSeries.coeff i (opPsi G)) = co (opPsi G) i j from rfl, op_co_psi]
  simp

theorem coeff_restrictYZero_toPlane (G : MvPowerSeries (Fin 2) K) (e : Unit →₀ ℕ) :
    MvPowerSeries.coeff e (restrictYZero (opPsi G)) = MvPowerSeries.coeff (Finsupp.single 0 (e ())) G := by
  have h1 : MvPowerSeries.coeff e (restrictYZero (opPsi G)) = co (opPsi G) (e ()) 0 := by
    have he : e = Finsupp.single () (e ()) := by ext; simp
    rw [he]
    show PowerSeries.coeff _ (restrictYZero (opPsi G)) = _
    simp [restrictYZero, co, PowerSeries.coeff_map]
  rw [h1, op_co_psi]
  simp

theorem restrictYZero_toPlane_subst {h : ℕ} {a : Fin h → MvPowerSeries (Fin 2) K}
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (F : MvPowerSeries (Fin h) K) :
    restrictYZero (opPsi (MvPowerSeries.subst a F)) = MvPowerSeries.subst (fun i => restrictYZero (opPsi (a i))) F := by
  refine ringHom_subst_comm_of_coeff_selection (restrictYZero.comp opPsi : MvPowerSeries (Fin 2) K →+* MvPowerSeries Unit K)
    (fun e => ⟨Finsupp.single 0 (e ()), 1, fun G => by rw [one_mul]; exact coeff_restrictYZero_toPlane G e⟩)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero ha) (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_) F
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show MvPowerSeries.coeff 0 (restrictYZero (opPsi (a i))) = 0
  rw [coeff_restrictYZero_toPlane]
  simpa using ha i

theorem restrictYZero_planeExp₂ (b c : K) : restrictYZero (ex b c) = es b := by
  have hc : PowerSeries.constantCoeff (es c) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_scaledExp]; simp
  ext n
  simp [hc, restrictYZero, ex, PowerSeries.coeff_map, PowerSeries.coeff_mk, coeff_scaledExp]

end
end AbsoluteGrothendieck.ConstantClassPlane.Onp
