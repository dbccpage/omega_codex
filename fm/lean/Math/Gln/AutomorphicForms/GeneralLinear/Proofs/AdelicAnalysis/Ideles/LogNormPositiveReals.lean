import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.LogNormFinite
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleLogNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem ln_eq_log_norm_pinf_of_integral_unit (u : (Ad k)ˣ) (h1 : IsIntegralAdele₂ u.val) (h2 : IsIntegralAdele₂ (u⁻¹ : (Ad k)ˣ).val) :
    ln u = Real.log (mixedEmbedding.norm (pinf u.val)) := by
  unfold ln
  rw [finprod_eq_one_of_forall_eq_one fun v => norm_pv_eq_one_of_le_one_of_inv_le_one u v (h1 v) (h2 v), mul_one]

theorem continuous_ideleLogNorm (hb : AdeleComponentProperties k) : Continuous (ln (k := k)) := by
  have fc : Continuous fun u : (Ad k)ˣ => Real.log (mixedEmbedding.norm (pinf u.val)) := by
    refine Continuous.log ?_ fun u => (nrm_pos u).ne'
    exact (mixedEmbedding.continuous_norm k).comp (hb.cont.1.comp Units.continuous_val)
  have W : IsOpen {u : (Ad k)ˣ | IsIntegralAdele₂ u.val ∧ IsIntegralAdele₂ (u⁻¹ : (Ad k)ˣ).val} :=
    (hb.opn.isOpen.preimage Units.continuous_val).inter (hb.opn.isOpen.preimage Units.continuous_coe_inv)
  rw [continuous_iff_continuousAt]
  intro a
  have hm : Continuous fun x : (Ad k)ˣ => a⁻¹ * x := continuous_const.mul continuous_id
  have hU : {x : (Ad k)ˣ | IsIntegralAdele₂ (a⁻¹ * x).val ∧ IsIntegralAdele₂ ((a⁻¹ * x)⁻¹ : (Ad k)ˣ).val} ∈ 𝓝 a := by
    refine (W.preimage hm).mem_nhds ?_
    show IsIntegralAdele₂ (a⁻¹ * a).val ∧ IsIntegralAdele₂ ((a⁻¹ * a)⁻¹ : (Ad k)ˣ).val
    rw [inv_mul_cancel, inv_one, Units.val_one]
    exact ⟨fun v => by simp, fun v => by simp⟩
  have hc : Continuous fun x : (Ad k)ˣ => ln a + Real.log (mixedEmbedding.norm (pinf (a⁻¹ * x).val)) :=
    continuous_const.add (fc.comp hm)
  refine hc.continuousAt.congr ?_
  filter_upwards [hU] with x hx
  show ln a + Real.log (mixedEmbedding.norm (pinf (a⁻¹ * x).val)) = ln x
  rw [← ln_eq_log_norm_pinf_of_integral_unit _ hx.1 hx.2, ← ideleLogNorm_mul hb, mul_inv_cancel_left]

theorem ln_principal_idele_eq_zero (hb : AdeleComponentProperties k) (x : kˣ) : ln (Units.map (algebraMap k (Ad k)).toMonoidHom x) = 0 := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have e : ∏ᶠ v : Pl k, ‖pv v (algebraMap k (Ad k) x)‖ = ∏ᶠ w : FinitePlace k, w x := by
    refine Eq.trans ?_ (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w : FinitePlace k => w x))
    refine finprod_congr fun v => ?_
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, (hb.alg x).2.1 v]
    rfl
  unfold ln
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [(hb.alg x).1, mixedEmbedding.norm_eq_norm, e, FinitePlace.prod_eq_inv_abs_norm hx]
  push_cast
  rw [mul_inv_cancel₀ (by simp [hx]), Real.log_one]

theorem zr_val_eq_one_add_einf (x : ℝ) :
    (zr k x).val = 1 + infiniteInclusion (algebraMap ℝ (EE k) (Real.exp (x / Module.finrank ℚ k)) - 1) := by
  rw [zr, Matrix.GeneralLinearGroup.val_det_apply, jE, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb,
    ← Matrix.GeneralLinearGroup.val_det_apply, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]
  rfl

theorem one_add_infiniteAdele_mul_sub_one (a b : EE k) : (1 + infiniteInclusion (a * b - 1) : Ad k) = (1 + infiniteInclusion (a - 1)) * (1 + infiniteInclusion (b - 1)) := by
  have : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
  rw [this, map_add, map_add, map_mul]; ring

theorem positiveRealIdele_add (x y : ℝ) : zr k (x + y) = zr k x * zr k y := by
  apply Units.ext
  rw [Units.val_mul, zr_val_eq_one_add_einf, zr_val_eq_one_add_einf, zr_val_eq_one_add_einf, add_div, Real.exp_add, map_mul, one_add_infiniteAdele_mul_sub_one]

theorem positiveRealIdele_zero : zr k 0 = 1 := by
  apply Units.ext
  rw [zr_val_eq_one_add_einf, zero_div, Real.exp_zero, map_one, sub_self, map_zero, add_zero, Units.val_one]

theorem positiveRealIdele_inv (x : ℝ) : (zr k x)⁻¹ = zr k (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [← positiveRealIdele_add, add_neg_cancel, positiveRealIdele_zero])

theorem continuous_zr (hb : AdeleComponentProperties k) : Continuous (zr k) := by
  have hv : Continuous fun x : ℝ => (zr k x).val := by
    simp only [zr_val_eq_one_add_einf]
    exact continuous_const.add (hb.cont.2.1.comp (((continuous_algebraMap ℝ (EE k)).comp
      (Real.continuous_exp.comp (continuous_id.div_const _))).sub continuous_const))
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simp only [positiveRealIdele_inv]
  exact hv.comp continuous_neg

theorem pinf_zr_eq_algebraMap_exp (hb : AdeleComponentProperties k) (x : ℝ) :
    pinf (zr k x).val = algebraMap ℝ _ (Real.exp (x / Module.finrank ℚ k)) := by
  rw [zr_val_eq_one_add_einf, map_add, map_one, (hb.infiniteEmbeddingComponents _).1, add_sub_cancel]

theorem pv_zr_eq_one (hb : AdeleComponentProperties k) (x : ℝ) (v : Pl k) : pv v (zr k x).val = 1 := by
  rw [zr_val_eq_one_add_einf, map_add, map_one, (hb.infiniteEmbeddingComponents _).2 v, add_zero]

theorem ideleLogNorm_positiveRealIdele (hb : AdeleComponentProperties k) (x : ℝ) : ln (zr k x) = x := by
  unfold ln
  rw [finprod_eq_one_of_forall_eq_one fun v => by rw [pv_zr_eq_one hb x v, norm_one], mul_one, pinf_zr_eq_algebraMap_exp hb,
    Algebra.algebraMap_eq_smul_one, mixedEmbedding.norm_smul, map_one, mul_one,
    abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, Real.log_exp]
  have : (Module.finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

end GeneralLinearForms.Proofs₂.IdeleLogNorm
