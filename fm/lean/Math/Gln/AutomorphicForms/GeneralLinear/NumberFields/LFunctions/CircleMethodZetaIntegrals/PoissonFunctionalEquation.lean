import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps
import Gln.GaussianModel.AllRanks.CuspForms.InvariantMeasure

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace PoissonNonsingularMatrices
open Grand.Jacquet Grand.Edge

theorem tsum_units {Φ : Mat r r E → ℂ} (h0 : ∀ X, X.det = 0 → Φ X = 0) (g y : GA r E) :
    ∑' γ : GL (Fin r) E, Φ (g⁻¹ * (global γ * y)).1 = theta Φ g y := by
  rw [theta, ← Function.Injective.tsum_eq (g := (Units.val : GL (Fin r) E → _)) Units.val_injective]
  · simp only [rationalMatrix_val, Units.val_mul, Matrix.mul_assoc]
  · intro t ht
    have : IsUnit t := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      refine fun hd => ht (h0 _ ?_)
      have : (rationalMatrix t).det = 0 := by
        have := (algebraMap E (Adele E)).map_det t
        rw [hd, map_zero] at this; exact this.symm
      rw [Matrix.det_mul, Matrix.det_mul, this]; simp
    exact this

theorem mirror_eq (Φ : Mat r r E → ℂ) (x : GA r E) : mirror Φ x = power (-r) x * hat Φ (x⁻¹).1 := rfl

theorem tsum_mirror {Φ : Mat r r E → ℂ} (hΦ : IsBruhat Φ) (h0 : ∀ X, X.det = 0 → hat Φ X = 0) (g y : GA r E) :
    ∑' γ : GL (Fin r) E, mirror Φ (g⁻¹ * (global γ * y)) = theta Φ g y := by
  rw [hΦ.theta_eq, ← tsum_units h0, ← tsum_mul_left, ← (Equiv.inv (GL (Fin r) E)).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [mirror_eq]
  congr 1
  · simp only [power, detPos_mul, detPos_global, Grand.Edge.detPos_inv]
    push_cast; congr 1; ring
  · simp [mul_assoc]

theorem unfold {k f : GA r E → ℂ} {η : ℝ → ℂ} (hf : Aut f) (hk : Integrable (fun x => η (detPos x) * k x) .haar) (g : GA r E) :
    ∫ x, η (detPos x) * k x * f (g * x) ∂.haar =
      ∫ y, η (detPos (g⁻¹ * y)) * (∑' γ : GL (Fin r) E, k (g⁻¹ * (global γ * y))) * f y ∂vol r E := by
  obtain ⟨⟨hc, C, hC⟩, ha⟩ := hf
  have hi : Integrable (fun x => η (detPos x) * k x * f (g * x)) .haar :=
    hk.mul_bdd (hc.comp (continuous_const_mul g)).aestronglyMeasurable (.of_forall fun x => hC _)
  rw [← integral_mul_left_eq_self _ g⁻¹, ← integral_vol_tsum (hi.comp_mul_left g⁻¹)]
  congr 1; funext y
  simp only [mul_inv_cancel_left, ha, detPos_mul, detPos_global, zero_add, tsum_mul_left, tsum_mul_right]

theorem swap {Φ : Mat r r E → ℂ} {f : GA r E → ℂ} {η : ℝ → ℂ} (hΦ : IsBruhat Φ) (h0 : ∀ X, X.det = 0 → Φ X = 0 ∧ hat Φ X = 0) (hf : Aut f)
    (h1 : Integrable (fun x : GA r E => η (detPos x) * Φ x.1) .haar) (h2 : Integrable (fun x => η (detPos x) * mirror Φ x) .haar) (g : GA r E) :
    ∫ x, η (detPos x) * Φ x.1 * f (g * x) ∂.haar = ∫ x, η (detPos x) * mirror Φ x * f (g * x) ∂.haar := by
  rw [unfold (k := fun x => Φ x.1) hf h1, unfold hf h2]
  simp only [tsum_units fun X h => (h0 X h).1, tsum_mirror hΦ fun X h => (h0 X h).2]

theorem swap_set {Φ : Mat r r E → ℂ} {f : GA r E → ℂ} (hΦ : IsBruhat Φ) (h0 : ∀ X, X.det = 0 → Φ X = 0 ∧ hat Φ X = 0) (hf : Aut f)
    {s : Set ℝ} (hs : MeasurableSet s) {w : ℂ} (h1 : IntegrableOn (fun x : GA r E => power w x * Φ x.1) (detPos ⁻¹' s) .haar)
    (h2 : IntegrableOn (fun x : GA r E => power w x * mirror Φ x) (detPos ⁻¹' s) .haar) (g : GA r E) :
    ∫ x in detPos ⁻¹' s, power w x * Φ x.1 * f (g * x) ∂.haar = ∫ x in detPos ⁻¹' s, power w x * mirror Φ x * f (g * x) ∂.haar := by
  have hm : MeasurableSet (detPos ⁻¹' s : Set (GA r E)) := continuous_detPos.measurable hs
  have e : ∀ k : GA r E → ℂ, (detPos ⁻¹' s).indicator (fun x => power w x * k x) =
      fun x => s.indicator (fun t : ℝ => Complex.exp (-w * t)) (detPos x) * k x := fun k => by
    funext x; by_cases h : detPos x ∈ s <;> simp [Set.indicator, h, power]
  rw [← integrable_indicator_iff hm, e] at h1 h2
  have := swap hΦ h0 hf h1 h2 g
  simp only [mul_assoc] at this ⊢
  rwa [← integral_indicator hm, ← integral_indicator hm, e, e]

end PoissonNonsingularMatrices
open PoissonNonsingularMatrices Grand.Jacquet Grand.Edge

theorem s_poisson : St_poisson E := by
  intro r hr Φ f g w hΦ h0 hf
  have : NeZero r := ⟨by omega⟩
  have := isInvInvariant_haar (n := r) (E := E)
  have hk := integrable_kernel hΦ w
  obtain ⟨C, hC⟩ := hf.1.2
  have hb : ∀ {k : GA r E → ℂ}, Integrable k .haar → Integrable (fun x => k x * f (g * x)) .haar := fun hk =>
    hk.mul_bdd (hf.1.1.comp (continuous_const_mul g)).aestronglyMeasurable (.of_forall fun x => hC _)
  have hm : MeasurableSet (detPos ⁻¹' Set.Iic 0 : Set (GA r E)) := continuous_detPos.measurable measurableSet_Iic
  have k1 : ∀ x ∈ (detPos ⁻¹' Set.Iic 0 : Set (GA r E)), kernel Φ x = Φ x.1 := fun x hx => if_pos hx
  have k2 : ∀ x ∈ (detPos ⁻¹' Set.Iic 0 : Set (GA r E))ᶜ, kernel Φ x = mirror Φ x := fun x hx => if_neg hx
  have e : op Φ w f g = ∫ x in detPos ⁻¹' Set.Iic 0, power w x * Φ x.1 * f (g * x) ∂.haar +
      ∫ x in (detPos ⁻¹' Set.Iic 0)ᶜ, power w x * mirror Φ x * f (g * x) ∂.haar := by
    rw [op, zeta, ← integral_add_compl hm (hb hk)]
    congr 1
    · exact setIntegral_congr_fun hm fun x hx => by simp only [k1 x hx]
    · exact setIntegral_congr_fun hm.compl fun x hx => by simp only [k2 x hx]
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have h1 := integrable_power hΦ.rapid hw
    have := swap_set hΦ h0 hf (s := (Set.Iic 0)ᶜ) measurableSet_Iic.compl h1.integrableOn
      (hk.integrableOn.congr_fun (fun x hx => by simp only [k2 x hx]) hm.compl) g
    rw [Set.preimage_compl] at this
    rw [e, ← this, integral_add_compl hm (hb h1), act]
    simp only [mul_comm (power w _)]
  · have h1 := integrable_power (isBruhat_iff.1 hΦ).2 (z := r - w) (by simp only [Complex.sub_re, Complex.natCast_re]; linarith)
    have e2 : ∀ x : GA r E, power w x * mirror Φ x = power (r - w) x⁻¹ * hat Φ (x⁻¹).1 := fun x => by
      rw [mirror_eq, ← mul_assoc, ← power_add, power_inv]; congr 2; ring
    have h2 : Integrable (fun x : GA r E => power w x * mirror Φ x) .haar := by
      simp only [e2]; exact h1.comp_inv
    rw [e, swap_set hΦ h0 hf measurableSet_Iic (hk.integrableOn.congr_fun (fun x hx => by simp only [k1 x hx]) hm) h2.integrableOn g,
      integral_add_compl hm (hb h2), ← integral_inv_eq_self]
    simp only [e2, inv_inv, mul_comm (power _ _)]

end GeneralLinearForms.Arcs
