import Gln.GaussianModel.AllRanks.Zeta.CuspFormPeriods
import Gln.GaussianModel.AllRanks.Zeta.DeterminantPeriods

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Grand.Jacquet

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat rationalMatrix IsRapid IsBruhat hat power norm_power continuous_power)
open Real (exp)
open scoped ENNReal Classical
open Grand.Zeta (IsFrame IsTidy size Form)

variable {E : Type} [Field E] [NumberField E] {n : ℕ} [NeZero n] {f : GA n E → ℂ} {σ : ℝ}

omit [NeZero n] in
theorem zeta_ray (u) : (Zeta.ray u : GA n E) = ray u := rfl

variable (n E) in
theorem exists_reduction : ∃ r : GA n E → GA n E, Measurable r ∧ ∃ B ≥ 0, ∀ g, IsFrame (r g) ∧ size (r g) ≤ B * height g ∧ ∃ δ, r g = global δ * flatten g := by
  obtain ⟨B, b⟩ := exists_reduced_mem (Zeta.isOpen_tidy (n := n) (E := E)) (fun _ m _ => IsTidy.congr m) Zeta.exists_tidy
  obtain ⟨e, onto⟩ := exists_surjective_nat (GL (Fin n) E)
  let R (k) (g : GA n E) := global (e k) * flatten g
  have cont (k) : Continuous (R k) := continuous_flatten.const_mul _
  have ex (g) : ∃ k, IsTidy (R k g) ∧ size (R k g) ≤ (1 + n * (n * (2 * |B|))) * height g := by
    obtain ⟨γ, h, t, q, m⟩ := b g
    obtain ⟨k, s⟩ := onto γ⁻¹
    obtain rfl : R k g = h := by
      rw [← inv_mul_eq_iff_eq_mul.2 q, neg_div, scale_neg, _root_.mul_inv_rev, inv_inv, (commute_scale ..).eq, ← map_inv, ← s, mul_assoc]; rfl
    have := one_le_height g
    exact ⟨k, t, by grw [Zeta.size_le m, ← le_abs_self B]; linarith⟩
  exact ⟨fun g => R (Nat.find (ex g)) g, .find (p := fun k g => IsTidy (R k g) ∧ size (R k g) ≤ _ * height g) (fun k => (cont k).measurable)
    (fun k => (Zeta.isOpen_tidy.preimage (cont k)).measurableSet.inter
      (isClosed_le (Zeta.continuous_size.comp (cont k)) (continuous_height.const_mul _)).measurableSet) ex,
    1 + n * (n * (2 * |B|)), by positivity, fun g => ⟨⟨(Nat.find_spec (ex g)).1, by simp [R, detNorm_eq_exp]⟩, (Nat.find_spec (ex g)).2, _, rfl⟩⟩

theorem exists_form (c : IsCusp f) (d : Decays f) (z : ∀ t g, f (scale t * g) = f g) :
    ∃ φ : Form n E, ∀ Φ : Mat n n E → ℂ, IsRapid Φ → φ.period (thetaSum Φ) = period f (thetaSum Φ) := by
  obtain ⟨r, m, B, p, h⟩ := exists_reduction E n
  have t := c.1.measurable
  have k := t.nnnorm
  have phase : Measurable fun γ => f γ / ‖f γ‖ := t.div (Complex.measurable_ofReal.comp t.norm)
  refine ⟨⟨((unit n E).withDensity (‖f ·‖₊)).map r, _, phase, fun _ => by simp [div_self_le_one], ?_, fun K => ?_⟩, fun Φ R => funext fun u => ?_⟩
  · exact ((ae_map_iff (p := fun γ => IsTidy γ ∧ detNorm γ = 1) m.aemeasurable (Zeta.isOpen_tidy.measurableSet.inter
      (isClosed_eq continuous_detNorm continuous_const).measurableSet)).2 (.of_forall fun g => ⟨(h g).1.1, (h g).1.2⟩)).mono fun _ a => ⟨a.1, a.2⟩
  · obtain ⟨A, d⟩ := d K
    have s := (Zeta.continuous_size (n := n) (E := E)).measurable.pow_const K
    rw [integrable_map_measure s.aestronglyMeasurable m.aemeasurable, integrable_withDensity_iff_integrable_smul k]
    refine .of_bound (k.smul (s.comp m)).aestronglyMeasurable (B ^ K * A) (.of_forall fun g => ?_)
    have := Zeta.size_pos (r g)
    rw [Function.comp, NNReal.smul_def, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    grw [(h g).2.1, ← d g, coe_nnnorm]; apply le_of_eq; ring
  rw [Form.period, integral_map m.aemeasurable (by exact (phase.mul ((mild_thetaSum R).1.comp
    (continuous_const_mul _)).measurable).aestronglyMeasurable), integral_withDensity_eq_integral_smul k]
  refine integral_congr_ae (ae_unit.mono fun g o => ?_)
  obtain ⟨δ, e⟩ := (h g).2.2
  simp only [zeta_ray, e, (ray_comm u (global δ)).left_comm, thetaSum_global, c.left]
  by_cases q : f g = 0 <;> simp [flatten, o, ray, z, q, NNReal.smul_def, ← mul_assoc, mul_div_cancel₀]

end Grand.Jacquet
