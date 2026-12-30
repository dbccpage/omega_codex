import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.PowerSeriesBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
open PowerSeries Filter Topology AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC]

theorem c1_single (I : Fin (0 + 1) →₀ ℕ) : I = Finsupp.single 0 (I 0) := by
  ext i; rw [Subsingleton.elim (α := Fin 1) i 0]; simp

theorem coeff_inVariable_zero (f : PowerSeries CC) (I : Fin (0 + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (inV 0 f : PS 0 CC) = coeff (I 0) f := by
  rw [inV, coeff_subst_single, if_pos (c1_single I)]

def substFirstVariableAlgHom : PowerSeries CC →ₐ[CC] PS 0 CC := substAlgHom (HasSubst.X (0 : Fin (0 + 1)))

theorem substFirstVariableAlgHom_eq_inVariable (f : PowerSeries CC) : substFirstVariableAlgHom f = inV 0 f := by
  rw [substFirstVariableAlgHom, coe_substAlgHom, inV]

theorem c1_coeffV (f : PowerSeries CC) (I : Fin (0 + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (substFirstVariableAlgHom f) = coeff (I 0) f := by rw [substFirstVariableAlgHom_eq_inVariable, coeff_inVariable_zero]

theorem substFirstVariableAlgHom_inj {f g : PowerSeries CC} (h : substFirstVariableAlgHom f = substFirstVariableAlgHom g) : f = g := by
  ext n
  have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin (0 + 1)) n)) h
  simpa [c1_coeffV] using this

theorem exists_substFirstVariableAlgHom_eq (F : PS 0 CC) : ∃ f, substFirstVariableAlgHom f = F := by
  refine ⟨mk fun n => MvPowerSeries.coeff (Finsupp.single 0 n) F, ?_⟩
  ext I
  rw [c1_coeffV, coeff_mk, ← c1_single]

theorem constantCoeff_substFirstVariableAlgHom (f : PowerSeries CC) : MvPowerSeries.constantCoeff (substFirstVariableAlgHom f) = constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, c1_coeffV]; simp

theorem polydiscBound_substFirstVariableAlgHom_iff (r : Fin (0 + 1) → ℝ) (f : PowerSeries CC) (K : ℝ) : HasGaussNormLe r (substFirstVariableAlgHom f) K ↔ BoundedOnClosedDisc (r 0) f K := by
  have e : ∀ I : Fin (0 + 1) →₀ ℕ, ‖MvPowerSeries.coeff I (substFirstVariableAlgHom f)‖ * ∏ i, r i ^ I i =
      ‖coeff (I 0) f‖ * r 0 ^ I 0 := fun I => by rw [c1_coeffV]; simp
  have hi : Function.Injective fun I : Fin (0 + 1) →₀ ℕ => I 0 := fun I J h => by
    rw [c1_single I, c1_single J]; exact congrArg _ h
  refine and_congr ?_ ⟨fun h n => ?_, fun h I => by rw [e]; exact h _⟩
  · unfold MvPowerSeries.IsRestricted
    simp only [Finsupp.prod_pow, e, ← Nat.cofinite_eq_atTop]
    refine ⟨fun h => ?_, fun h => h.comp hi.tendsto_cofinite⟩
    have := h.comp (Finsupp.single_injective (0 : Fin (0 + 1))).tendsto_cofinite
    refine this.congr fun n => by simp
  · have := h (Finsupp.single 0 n)
    rw [e] at this; simpa using this

theorem subst_substFirstVariableAlgHom {z : PowerSeries CC} (hz : constantCoeff z = 0) (f : PowerSeries CC) :
    MvPowerSeries.subst (fun _ : Fin (0 + 1) => substFirstVariableAlgHom z) (substFirstVariableAlgHom f) = substFirstVariableAlgHom (f.subst z) := by
  have hz' : MvPowerSeries.constantCoeff (substFirstVariableAlgHom z) = 0 := by rw [constantCoeff_substFirstVariableAlgHom, hz]
  have h1 : MvPowerSeries.HasSubst (fun _ : Fin (0 + 1) => substFirstVariableAlgHom z) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hz'
  rw [substFirstVariableAlgHom_eq_inVariable (f.subst z), inV, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hz) (HasSubst.X 0),
    substFirstVariableAlgHom_eq_inVariable f, inV, subst_def, MvPowerSeries.subst_comp_subst_apply (HasSubst.X (0 : Fin (0 + 1))).const h1,
    subst_def]
  congr 1
  funext _
  rw [MvPowerSeries.subst_X h1, substFirstVariableAlgHom_eq_inVariable, inV]

theorem coordinateSubst_substFirstVariableAlgHom {u : Fin (0 + 1) → PowerSeries CC} (hu : constantCoeff (u 0) = 0) (f : PowerSeries CC) :
    sb u (substFirstVariableAlgHom f) = substFirstVariableAlgHom (f.subst (u 0)) := by
  rw [← subst_substFirstVariableAlgHom hu, sb]
  congr 1
  funext i
  rw [Subsingleton.elim (α := Fin 1) i 0, substFirstVariableAlgHom_eq_inVariable]

theorem twist_substFirstVariableAlgHom (c : CC) (f : PowerSeries CC) :
    tw (RingHom.id CC) (fun _ => c) (substFirstVariableAlgHom f) = substFirstVariableAlgHom (rescale c f) := by
  ext I
  rw [c1_coeffV, coeff_rescale, ← c1_coeffV]
  change (∏ i, c ^ I i) * _ = _
  simp

theorem coeff_expSeries_eq_pow_div_factorial₃ [CharZero CC] (y : CC) (n : ℕ) : coeff n (es y) = y ^ n / (n.factorial : CC) := by
  rw [es, coeff_rescale, coeff_exp]; simp [div_eq_mul_inv]

theorem exp_eq_substFirstVariableAlgHom_expSeries [CharZero CC] (y : Fin (0 + 1) → CC) : (ex y : PS 0 CC) = substFirstVariableAlgHom (es (y 0)) := by
  ext I
  rw [c1_coeffV, coeff_expSeries_eq_pow_div_factorial₃]
  change (∏ i, y i ^ I i / ((I i).factorial : CC)) = _
  simp

theorem rescale_expSeries [CharZero CC] (y c : CC) : rescale c (es y) = es (c * y) := by
  ext n; rw [coeff_rescale, coeff_expSeries_eq_pow_div_factorial₃, coeff_expSeries_eq_pow_div_factorial₃, mul_pow]; ring

theorem c1_le_rescale {r K : ℝ} (c : CC) {f : PowerSeries CC} : BoundedOnClosedDisc r (rescale c f) K ↔ BoundedOnClosedDisc (‖c‖ * r) f K := by
  have e : ∀ n, ‖coeff n (rescale c f)‖ * r ^ n = ‖coeff n f‖ * (‖c‖ * r) ^ n := fun n => by
    rw [coeff_rescale, norm_mul, norm_pow, mul_pow]; ring
  simp only [BoundedOnClosedDisc, e]

theorem c1_subst_rescale {z : PowerSeries CC} (hz : constantCoeff z = 0) (c : CC) (f : PowerSeries CC) :
    (rescale c f).subst z = f.subst (C c * z) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' c) (HasSubst.of_constantCoeff_zero' hz),
    subst_smul (HasSubst.of_constantCoeff_zero' hz), subst_X (HasSubst.of_constantCoeff_zero' hz), smul_eq_C_mul]

theorem c1_rescale_subst {z : PowerSeries CC} (hz : constantCoeff z = 0) (c : CC) (f : PowerSeries CC) :
    rescale c (f.subst z) = f.subst (rescale c z) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hz) (HasSubst.smul_X' c),
    ← rescale_eq_subst]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LineCoordinates
