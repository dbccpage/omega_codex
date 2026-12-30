import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.JointEigenvector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.ClassicalMaassForms

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

omit [AdeleTopologyProperties k] in
theorem central_invariant_twist (O : ReductionTheory.OmApi k n) {η : (Ad k)ˣ →* ℂ} {u : ℝ} {φ w : G k n → ℂ} (h0 : φ ≠ 0) (hφ : ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g) (hz : IsPositiveScalarInvariant (ClassicalMaassForms.tw u φ))
    (hw : ∀ z g, w (blockScalarDiagonal n z * g) = η z * w g) : IsPositiveScalarInvariant (ClassicalMaassForms.tw u w) := fun x g => by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have hg' : φ g₀ * exp (u * lnd g₀ * I) ≠ 0 := mul_ne_zero hg (exp_ne_zero _)
  have e : ∀ g, exp (u * lnd (blockScalarDiagonal n (zr k x) * g : G k n) * I) = exp (u * lnd (blockScalarDiagonal n (zr k x) : G k n) * I) * exp (u * lnd g * I) := fun g => by
    rw [O.lnd.2.1, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 := hz x g₀
  simp only [ClassicalMaassForms.tw, hφ, hw, e] at h1 ⊢
  have h2 : η (zr k x) * exp (u * lnd (blockScalarDiagonal n (zr k x) : G k n) * I) = 1 := mul_right_cancel₀ hg' (by linear_combination h1)
  linear_combination (w g * exp (u * lnd g * I)) * h2

theorem mid (b : ConverseTheoremPreliminaries.St_base) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (Etw : St_Etw) (kerM : ArchimedeanModels.LevelKernelWithSmallSupportExists) (god : KernelsHeckeCharacters.GodementBound) (hn : 0 < n) [IsFiniteMeasure (mu0 k n)]
    {η : (Ad k)ˣ →* ℂ} {S : Set (Pl k)} {a : Sys k} {M : (Ad k)ˣ} {u : ℝ} (V : Submodule ℂ (AdelicBoundedContinuous k n)) (hV : ∀ w, w ∈ V ↔ In η S a w ∧ Lev Set.univ M w)
    (hz : ∀ w ∈ V, IsPositiveScalarInvariant (ClassicalMaassForms.tw u w)) (ψ : AdelicBoundedContinuous k n) (hψ : ψ ∈ V) (h0 : ip ψ ψ ≠ 0) :
    ∃ (A : G k n → ℂ) (hA : Integrable A Measure.haar) (C : ℝ), 0 ≤ C ∧ (∀ y, A y⁻¹ = conj (A y)) ∧ (∀ w ∈ V, cb hA measurable_id w ∈ V ∧ ‖cb hA measurable_id w‖ ≤ C * ∫ g, ‖w g‖ ∂mu0 k n) ∧
      ip (cb hA measurable_id ψ) ψ ≠ 0 := by
  have O := b.om k n
  have Cm := b.cmp k n
  have hc : ∀ v ∉ S, (a v).card = n := fun v hv => (((hV ψ).1 hψ).1.2.2 v hv).1
  have ex : ∀ g y : G k n, exp (u * lnd (g * y) * I) = exp (u * lnd g * I) * exp (u * lnd y * I) := fun g y => by
    rw [O.lnd.2.1, ← Complex.exp_add]; congr 1; push_cast; ring
  have n1 : ∀ g : G k n, ‖exp (u * lnd g * I)‖ = 1 := fun g => by rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have ec : Continuous fun g : G k n => exp (u * lnd g * I) := by have := O.lnd.1; fun_prop
  have l1 : lnd (1 : G k n) = 0 := by have := O.lnd.2.1 1 1; rw [mul_one] at this; linarith
  let c : G k n → ℂ := fun y => exp (u * lnd y * I) * ip (fun g => ψ (g * y)) ψ
  have cc : Continuous c := ec.mul (continuous_of_dominated (bound := fun _ => ‖ψ‖ * ‖ψ‖)
    (fun y => ((ψ.continuous.comp (continuous_mul_const y)).mul (continuous_conj.comp ψ.continuous)).aestronglyMeasurable)
    (fun y => .of_forall fun g => by
      rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (ψ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (integrable_const _) (.of_forall fun g => (ψ.continuous.comp (continuous_const_mul g)).mul continuous_const))
  have c1 : c 1 = ip ψ ψ := by simp [c, l1]
  have cl : ∀ y z, Near Set.univ 0 M z → c (y * z) = c y := fun y z hz => by
    have L := (Etw k n u ψ).2.2.2.2.2.1 M ((hV ψ).1 hψ).2
    simp only [c, ip, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have := L z (g * y) hz
    simp only [ClassicalMaassForms.tw] at this
    rw [mul_assoc g, ex g, ex g] at this
    refine mul_left_cancel₀ (exp_ne_zero (u * lnd g * I)) ?_
    linear_combination conj (ψ g) * this
  obtain ⟨α, K, hα⟩ := kerM k n M {x | ‖c (jE x) - ip ψ ψ‖ < ‖ip ψ ψ‖ / 2} ((isOpen_lt ((cc.comp Cm.cont.2.1).sub continuous_const).norm continuous_const).mem_nhds
    (by simp [c1, h0]))
  have ia : Integrable α (Measure.haar : Measure (G k n)) := K.cont.integrable_of_hasCompactSupport K.cpt
  have cs : HasCompactSupport fun y => (α y : ℂ) := K.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) ofReal_zero
  have hA : Integrable (fun y => (α y : ℂ) * exp (u * lnd y * I)) (Measure.haar : Measure (G k n)) :=
    ((continuous_ofReal.comp K.cont).mul ec).integrable_of_hasCompactSupport cs.mul_right
  obtain ⟨C, hC⟩ := god k n M α hn K
  refine ⟨_, hA, max C 0, le_max_right _ _, fun y => ?_, fun w hw => ⟨?_, ?_⟩, ?_⟩
  · have e : lnd y⁻¹ = -lnd y := by have := O.lnd.2.1 y⁻¹ y; rw [inv_mul_cancel, l1] at this; linarith
    rw [K.inv, e, map_mul, conj_ofReal, ← Complex.exp_conj]; simp
  · obtain ⟨i1, i2⟩ := (hV w).1 hw
    have e : ∀ y, (α y : ℂ) * exp (u * lnd y * I) ≠ 0 → RightTranslationOperator₂ (id y) w = RightTranslationOperator₂ (jE (glInfiniteComponent y)) w := fun y hy => BoundedContinuousFunction.ext fun g => by
      have := i2 _ (g * jE (glInfiniteComponent y)) (K.fin y fun h => hy (by rw [h]; simp))
      rw [mul_assoc, mul_inv_cancel_left] at this
      exact this
    have R := (hsp k n η S Set.univ a M hc).2 w
    exact (hV _).2 ⟨in_cb_of_in_translate b hA _ w η S a hc fun y hy => by rw [e y hy]; exact R.1 _ (fun v _ => (Cm.jE _).2 v) i1, lev_cb_of_lev_translate hA _ w _ M fun y hy => by rw [e y hy]; exact R.2 _ i2⟩
  · obtain ⟨t1, t2, -, -, t3, -⟩ := Etw k n u w
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).2 fun g => ?_
    have h1 := hC _ (t1 w.continuous) (t3 ((hV w).1 hw).1.1) (hz w hw) g
    have e1 : cv α (ClassicalMaassForms.tw u w) g = exp (u * lnd g * I) * cb hA measurable_id w g := by
      rw [cb_apply_eq_integral, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [ClassicalMaassForms.tw, ex, id]; ring
    have e2 : ∀ g, ‖ClassicalMaassForms.tw u w g‖ₑ = ‖w g‖ₑ := fun g => by rw [← ofReal_norm, t2, ofReal_norm]
    simp only [e2] at h1
    rw [← ofReal_integral_norm_eq_lintegral_enorm (w.integrable _), ← ofReal_norm, e1, norm_mul, n1, one_mul] at h1
    have h2 : ENNReal.ofReal C * ENNReal.ofReal (∫ x, ‖w x‖ ∂mu0 k n) ≤ ENNReal.ofReal (max C 0 * ∫ x, ‖w x‖ ∂mu0 k n) := by
      rw [ENNReal.ofReal_mul (le_max_right _ _)]
      gcongr
      exact le_max_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) (integral_nonneg fun _ => norm_nonneg _))).1 (h1.trans h2)
  · rw [ip_cb_left_eq_integral]
    simp only [mul_assoc (α _ : ℂ)]
    refine ne0 (Φ := c) ia K.pos.2 (K.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero K.cpt K.pos.2 K.pos.1.ne') h0
      (((continuous_ofReal.comp K.cont).mul cc).integrable_of_hasCompactSupport cs.mul_right) fun y hy => ?_
    have := cl (jE (glInfiniteComponent y)) _ (K.fin y hy)
    rw [mul_inv_cancel_left] at this
    rw [this]; exact (hα y hy).le

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec
