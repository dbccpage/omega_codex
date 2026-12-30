import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.InvertibleMatrices

open Matrix MeasureTheory Topology Set
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem me : MeasurableEmbedding (e : GL (Fin n) K → Mx n K) := emb.measurableEmbedding
def r (x : Mx n K) : GL (Fin n) K := Function.extend e id (fun _ => 1) x
theorem r_e (g : GL (Fin n) K) : r (e g) = g := emb.injective.extend_apply _ _ g
theorem meas_r : Measurable (r : Mx n K → GL (Fin n) K) := me.measurable_extend measurable_id measurable_const
theorem range_e : range (e : GL (Fin n) K → Mx n K) = {x | IsUnit (of x)} := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, by rw [e, hg]; rfl⟩
theorem e_r {x : Mx n K} (h : IsUnit (of x)) : e (r x) = x := by
  have : x ∈ range (e : GL (Fin n) K → Mx n K) := by rw [range_e]; exact h
  obtain ⟨g, rfl⟩ := this
  rw [r_e]

def δ (x : Mx n K) : ℝ≥0∞ := ENNReal.ofReal (‖(of x).det‖⁻¹ ^ n)
def dn (g : GL (Fin n) K) : ℝ≥0∞ := ENNReal.ofReal (‖g.val.det‖ ^ n)
theorem cont_det : Continuous fun x : Mx n K => (of x).det := Continuous.matrix_det continuous_id
theorem meas_δ : Measurable (δ : Mx n K → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp ((cont_det.measurable.norm.inv).pow_const n)
theorem det_ne (g : GL (Fin n) K) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
theorem dn_δ (g : GL (Fin n) K) : dn g * δ (e g) = 1 := by
  have h : ‖g.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (det_ne g)
  have h2 : (of (e g)).det = g.val.det := rfl
  rw [dn, δ, h2, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ h, one_pow, ENNReal.ofReal_one]
theorem δ_mul (x y : Mx n K) : δ (of.symm (of x * of y)) = δ x * δ y := by
  have h2 : (of (of.symm (of x * of y))).det = (of x).det * (of y).det := Matrix.det_mul _ _
  rw [δ, δ, δ, h2, norm_mul, mul_inv, mul_pow, ENNReal.ofReal_mul (by positivity)]
theorem δ_ne {x : Mx n K} (h : IsUnit (of x)) : δ x ≠ 0 := by
  rw [← e_r h]
  intro h0
  have := dn_δ (r x)
  rw [h0, mul_zero] at this
  exact zero_ne_one this
theorem dn_ne (g : GL (Fin n) K) : dn g ≠ 0 ∧ dn g ≠ ⊤ := by
  refine ⟨fun h0 => ?_, ENNReal.ofReal_ne_top⟩
  have := dn_δ g
  rw [h0, zero_mul] at this
  exact zero_ne_one this

def G (L : Measure (Mx n K)) : Measure (GL (Fin n) K) := (L.withDensity δ).comap e

theorem lint (L : Measure (Mx n K)) (hU : ∀ᵐ x ∂L, IsUnit (of x)) (f : GL (Fin n) K → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ g, f g ∂G L = ∫⁻ x, δ x * f (r x) ∂L := by
  have h1 : (G L).map e = L.withDensity δ := by
    rw [G, me.map_comap, Measure.restrict_eq_self_of_ae_mem]
    rw [range_e]
    exact (withDensity_absolutelyContinuous L δ).ae_le hU
  calc ∫⁻ g, f g ∂G L = ∫⁻ g, (fun x => f (r x)) (e g) ∂G L := by simp [r_e]
    _ = ∫⁻ x, f (r x) ∂(G L).map e := ((me (K := K) (n := n)).lintegral_map (μ := G L) (fun x => f (r x))).symm
    _ = _ := by
      rw [h1]
      exact lintegral_withDensity_eq_lintegral_mul _ meas_δ (hf.comp meas_r)

theorem trans (L : Measure (Mx n K)) (hU : ∀ᵐ x ∂L, IsUnit (of x)) (τ : GL (Fin n) K → GL (Fin n) K)
    (T : Mx n K → Mx n K) (hτ : Measurable τ) (hT : Measurable T) (hc : ∀ g, e (τ g) = T (e g)) (a b : ℝ≥0∞)
    (hL : L.map T = a • L) (hδ : ∀ x, δ x = b * δ (T x)) : (G L).map τ = (b * a) • G L := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hτ, lint L hU (fun g => f (τ g)) (hf.comp hτ), lintegral_smul_measure, lint L hU f hf]
  have hm : Measurable fun y : Mx n K => δ y * f (r y) := meas_δ.mul (hf.comp meas_r)
  calc ∫⁻ x, δ x * f (τ (r x)) ∂L = ∫⁻ x, b * (δ (T x) * f (r (T x))) ∂L := by
        refine lintegral_congr_ae (hU.mono fun x hx => ?_)
        have h3 : r (T x) = τ (r x) := by
          conv_lhs => rw [← e_r hx, ← hc, r_e]
        beta_reduce
        rw [h3, ← mul_assoc, ← hδ x]
    _ = b * ∫⁻ x, (fun y => δ y * f (r y)) (T x) ∂L := lintegral_const_mul _ (hm.comp hT)
    _ = b * ∫⁻ y, δ y * f (r y) ∂(L.map T) := by rw [lintegral_map hm hT]
    _ = _ := by rw [hL, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem ne0 (L : Measure (Mx n K)) (hU : ∀ᵐ x ∂L, IsUnit (of x)) (h : L ≠ 0) : G L ≠ 0 := by
  intro h0
  have h1 := lint L hU 1 measurable_one
  rw [h0] at h1
  simp only [lintegral_zero_measure, Pi.one_apply, mul_one] at h1
  have h2 := (lintegral_eq_zero_iff meas_δ).1 h1.symm
  apply h
  rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
  filter_upwards [h2, hU] with x h3 h4 using δ_ne h4 h3

theorem aeP (L : Measure (Mx n K)) (P : Subgroup (GL (Fin n) K)) (h : ∀ᵐ x ∂L, ∃ p ∈ P, p.val = of x) :
    ∀ᵐ g ∂G L, g ∈ P := by
  rw [ae_iff, G, me.comap_apply]
  apply withDensity_absolutelyContinuous
  refine measure_mono_null ?_ (ae_iff.1 h)
  rintro _ ⟨g, hg, rfl⟩ ⟨p, hp, hpg⟩
  exact hg ((Units.ext hpg : p = g) ▸ hp)

theorem fin (L : Measure (Mx n K)) [IsFiniteMeasureOnCompacts L] : IsFiniteMeasureOnCompacts (G L) := by
  refine ⟨fun C hC => ?_⟩
  have hC' : IsCompact (e '' C) := hC.image emb.continuous
  have hcont : Continuous fun g : GL (Fin n) K => ‖g.val.det‖⁻¹ ^ n :=
    (((cont_det.comp emb.continuous).norm).inv₀ fun g => norm_ne_zero_iff.2 (det_ne g)).pow n
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hcont.continuousOn
  rw [G, me.comap_apply, withDensity_apply _ hC'.measurableSet]
  calc ∫⁻ x in e '' C, δ x ∂L ≤ ∫⁻ _ in e '' C, ENNReal.ofReal B ∂L := by
        refine setLIntegral_mono' hC'.measurableSet ?_
        rintro _ ⟨g, hg, rfl⟩
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB g hg))
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top

end GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
