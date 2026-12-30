import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped RamanujanBound.Change.Constant ENNReal
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_cell_equiv (e : (ι → Adele E) ≃ᵐ (ι → Adele E)) (m : MeasurePreserving e) (e' : (ι → E) ≃ (ι → E))
    (h : ∀ v x, e (rat v + x) = rat (e' v) + e x) {f : (ι → Adele E) → V} (p : ∀ v x, f (rat v + x) = f x) :
    ∫ x, f (e x) ∂cell E ι = ∫ x, f x ∂cell E ι := by
  have d := (Constant.fundamental_cell (E := E) (ι := ι)).image_of_equiv e.toEquiv m.symm.quasiMeasurePreserving e'.symm
    fun v x => (h _ x).trans (congrArg (rat · + _) (e'.apply_symm_apply v))
  rw [cell_eq, ← m.setIntegral_image_emb e.measurableEmbedding]
  exact d.setIntegral_eq Constant.fundamental_cell p

theorem integral_box (f : (Fin n → Fin n → Adele E) → V) : ∫ x, f x ∂box n E = ∫ y, f y.curry ∂cell E (Fin n × Fin n) := by
  have := Measure.infinitePi_map_curry fun (_ _ : Fin n) => volume.restrict (domain E)
  simp only [Measure.infinitePi_eq_pi] at this
  exact (MeasurePreserving.integral_comp' ⟨MeasurableEquiv.measurable _, this⟩ f).symm

def mulVecEquiv (g : GA n E) : (Fin n → Adele E) ≃ᵐ (Fin n → Adele E) :=
  Homeomorph.toMeasurableEquiv ⟨⟨(g.1 *ᵥ ·), (g⁻¹.1 *ᵥ ·), fun _ => by simp [-coe_units_inv], fun _ => by simp [-coe_units_inv]⟩,
    continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩

theorem mulVecEquiv_apply (g : GA n E) (x) : mulVecEquiv g x = g.1 *ᵥ x := rfl

theorem lintegral_mulVec (g : GA n E) (f : (Fin n → Adele E) → ℝ≥0∞) : ∫⁻ x, f (g.1 *ᵥ x) = .ofReal (detNorm g)⁻¹ * ∫⁻ x, f x := by
  have e (f : (Fin n → Adele E) → ℝ≥0∞) : ∫⁻ x, f x = ∫⁻ x : Fin n × Fin 1 → Adele E, f fun i => x (i, 0) :=
    ((volume_measurePreserving_piCongrLeft (fun _ => Adele E) (Equiv.prodUnique (Fin n) (Fin 1)).symm).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _) f).symm
  rw [e, e f]
  convert Constant.lintegral_levi (g, (1 : GA 1 E)) fun x => f fun i => x (i, 0) using 3
  · simp only [Constant.smul_eq_flat, inv_one, Units.val_one, Matrix.mul_one]; rfl
  · simp [Constant.rho, detNorm_eq_exp, ← Real.exp_neg]; ring

theorem volume_preimage_mulVec (g : GA n E) {s : Set (Fin n → Adele E)} (m : MeasurableSet s) :
    volume ((g.1 *ᵥ ·) ⁻¹' s) = .ofReal (detNorm g)⁻¹ * volume s := by
  rw [← lintegral_indicator_one m, ← lintegral_mulVec]
  exact (lintegral_indicator_one ((mulVecEquiv g).measurable m)).symm

theorem preserving_mulVec {g : GA n E} (e : detNorm g = 1) : MeasurePreserving (mulVecEquiv g) :=
  ⟨MeasurableEquiv.measurable _, Measure.ext fun s m => by
    rw [MeasurableEquiv.map_apply]
    exact (volume_preimage_mulVec g m).trans (by rw [e, inv_one, ENNReal.ofReal_one, one_mul])⟩

theorem integral_cell_mulVec (γ : GL (Fin n) E) {f : (Fin n → Adele E) → V} (p : ∀ v x, f (rat v + x) = f x) :
    ∫ x, f ((global γ).1 *ᵥ x) ∂cell E (Fin n) = ∫ x, f x ∂cell E (Fin n) := by
  simp only [← mulVecEquiv_apply]
  refine integral_cell_equiv _ (preserving_mulVec (detNorm_global γ)) (MulAction.toPerm γ) (fun v x => ?_) p
  rw [mulVecEquiv_apply, mulVecEquiv_apply, mulVec_add, global_mulVec, show MulAction.toPerm γ v = γ.1 *ᵥ v from rfl]

end Grand.Cusp
