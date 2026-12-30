import Gln.AutomorphicForms.GeneralLinear.LocalSphericalIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

theorem pure_sum {X : Type} [MeasurableSpace X] (μ : Measure X) (T : ℕ → Set X) (hT : ∀ i, MeasurableSet (T i))
    (hd : Pairwise (Function.onFun Disjoint T)) (hU : ⋃ i, T i = Set.univ) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hμ : ∀ i, μ (T i) = ENNReal.ofReal (t i)) (c : ℕ → ℂ) (f : X → ℂ) (hf : ∀ i, ∀ x ∈ T i, f x = c i)
    (hs : Summable fun i => ‖c i‖ * t i) : Integrable f μ ∧ HasSum (fun i => c i * t i) (∫ x, f x ∂μ) := by
  have hr : ∀ i, μ.real (T i) = t i := fun i => by rw [measureReal_def, hμ, ENNReal.toReal_ofReal (ht i)]
  have hi : ∀ i, IntegrableOn f (T i) μ := fun i =>
    (integrableOn_const (C := c i) (by rw [hμ]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx => (hf i x hx).symm) (hT i)
  have h1 : ∀ i, ∫ a in T i, ‖f a‖ ∂μ = ‖c i‖ * t i := fun i => by
    rw [setIntegral_congr_fun (hT i) (g := fun _ => ‖c i‖) (fun x hx => by simp only [hf i x hx]),
      setIntegral_const, hr, smul_eq_mul, mul_comm]
  have h2 : ∀ i, ∫ a in T i, f a ∂μ = c i * t i := fun i => by
    rw [setIntegral_congr_fun (hT i) (g := fun _ => c i) (hf i), setIntegral_const, hr, real_smul, mul_comm]
  have hI : IntegrableOn f (⋃ i, T i) μ :=
    integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [h1] using hs)
  have hS := hasSum_integral_iUnion hT hd hI
  rw [hU] at hI hS
  simp only [h2, Measure.restrict_univ] at hS
  exact ⟨integrableOn_univ.1 hI, hS⟩

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

def MeasureScalingHypothesis (v : Pl k) : Prop := ∀ c : (kv v)ˣ, (normalizedLocalHaarMeasure v).map (c.val * ·) = ENNReal.ofReal ‖c.val‖⁻¹ • normalizedLocalHaarMeasure v ∧
  ‖c.val‖ = q v ^ (-od c.val) ∧ (Unif v c → od c.val = 1) ∧ ∀ c' : (kv v)ˣ, od (c * c').val = od c.val + od c'.val

theorem exists_unit_order_eq (hc : MeasureScalingHypothesis v) (j : ℤ) : ∃ c : (kv v)ˣ, od c.val = j := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  let φ : (kv v)ˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun c => Multiplicative.ofAdd (od c.val)) (fun a b => by rw [(hc a).2.2.2 b]; rfl)
  have h := congrArg Multiplicative.toAdd (map_zpow φ ϖ j)
  refine ⟨ϖ ^ j, ?_⟩
  have h1 : Multiplicative.toAdd (φ ϖ) = 1 := (hc ϖ).2.2.1 hϖ
  rw [toAdd_zpow, h1, smul_eq_mul, mul_one] at h
  exact h

theorem ball (hq : 2 ≤ q v) (h1 : normalizedLocalHaarMeasure v {x | ‖x‖ ≤ 1} = 1) (hc : MeasureScalingHypothesis v) (j : ℤ) :
    normalizedLocalHaarMeasure v {x | ‖x‖ ≤ q v ^ j} = ENNReal.ofReal (q v ^ j) := by
  obtain ⟨c, hj⟩ := exists_unit_order_eq hc j
  have hq0 : 0 < q v := by linarith
  have hn : ‖c.val‖ = (q v ^ j)⁻¹ := by rw [(hc c).2.1, hj, _root_.zpow_neg]
  have h := congrArg (fun μ : Measure (kv v) => μ {x | ‖x‖ ≤ 1}) (hc c).1
  have hm : MeasurableSet {x : kv v | ‖x‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  simp only [Measure.smul_apply, smul_eq_mul, h1, mul_one] at h
  rw [Measure.map_apply (continuous_const_mul c.val).measurable hm, hn, inv_inv] at h
  rw [← h]; congr 1; ext x
  simp only [Set.mem_setOf_eq, Set.mem_preimage, norm_mul, hn]
  rw [inv_mul_le_iff₀ (zpow_pos hq0 j), mul_one]

theorem exists_unit_od_eq_of_mem_shell (hq : 2 ≤ q v) (hc : MeasureScalingHypothesis v) (j : ℤ) (x : kv v) (h1 : ‖x‖ ≤ q v ^ (j + 1)) (h2 : ¬ ‖x‖ ≤ q v ^ j) :
    ∃ y : (kv v)ˣ, y.val = x ∧ od y.val = -(j + 1) := by
  have hq1 : 1 < q v := by linarith
  have hx : x ≠ 0 := by
    rintro rfl; exact h2 (by rw [norm_zero]; exact (zpow_pos (by linarith) j).le)
  refine ⟨Units.mk0 x hx, rfl, ?_⟩
  have e := (hc (Units.mk0 x hx)).2.1
  rw [Units.val_mk0] at e ⊢
  rw [e, zpow_le_zpow_iff_right₀ hq1] at h1 h2
  omega

end GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
