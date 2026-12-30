import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.DoubleIntegralBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationDoubleIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation

theorem comb {x th u₁ u₂ a₁ a₂ p₁ p₂ P b K₁ K₂ C s₁ s₂ : ℝ} {i l A₁ A₂ D : ℕ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hth : th ≤ b * (a₁ * a₂))
    (h1 : a₁ * u₁ ^ (s₁ - i) ≤ K₁ * p₁ ^ A₁) (h2 : a₂ * u₂ ^ (s₂ - l) ≤ K₂ * p₂ ^ A₂)
    (hp₁ : 0 ≤ p₁) (hP₁ : p₁ ≤ P) (hp₂ : 0 ≤ p₂) (hP₂ : p₂ ≤ P) (hP : 1 ≤ P) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hC : x * P ^ (A₁ + A₂ + D) ≤ C) :
    x * th * (u₁ ^ s₁ * u₂ ^ s₂) / (u₁ ^ i * u₂ ^ l) ≤ b * K₁ * K₂ * C * P ^ (-(D : ℝ)) := by
  have e1 : u₁ ^ s₁ = u₁ ^ (s₁ - i) * u₁ ^ i := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu₁]; congr 1; ring
  have e2 : u₂ ^ s₂ = u₂ ^ (s₂ - l) * u₂ ^ l := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hu₂]; congr 1; ring
  have v1 : 0 ≤ u₁ ^ (s₁ - i) := Real.rpow_nonneg hu₁.le _
  have v2 : 0 ≤ u₂ ^ (s₂ - l) := Real.rpow_nonneg hu₂.le _
  rw [e1, e2]
  generalize u₁ ^ (s₁ - i) = v₁ at *
  generalize u₂ ^ (s₂ - l) = v₂ at *
  have hP0 : 0 < P := by linarith
  have e3 : x * th * (v₁ * u₁ ^ i * (v₂ * u₂ ^ l)) / (u₁ ^ i * u₂ ^ l) = x * th * (v₁ * v₂) := by
    field_simp
  have e4 : x * P ^ (A₁ + A₂) ≤ C * P ^ (-(D : ℝ)) := by
    rw [Real.rpow_neg hP0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hC
  rw [e3]
  calc x * th * (v₁ * v₂) ≤ x * (b * (a₁ * a₂)) * (v₁ * v₂) := by gcongr
    _ = x * b * ((a₁ * v₁) * (a₂ * v₂)) := by ring
    _ ≤ x * b * ((K₁ * p₁ ^ A₁) * (K₂ * p₂ ^ A₂)) := by gcongr
    _ ≤ x * b * ((K₁ * P ^ A₁) * (K₂ * P ^ A₂)) := by gcongr
    _ = b * K₁ * K₂ * (x * P ^ (A₁ + A₂)) := by rw [pow_add]; ring
    _ ≤ b * K₁ * K₂ * (C * P ^ (-(D : ℝ))) := by gcongr
    _ = _ := by ring

theorem bn_ite_inv {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {C : ℝ} {x : GL (Fin n) 𝕜} (h : HasEntriesBoundedBy C x) (e : Bool) :
    HasEntriesBoundedBy C (if e then x⁻¹ else x) := by
  cases e
  · simpa using h
  · simpa using entryBound_inv₂ h

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → GLProductIntegralConvergence := by
  intro _ 𝕜 _ _ _ μ hμ i l X θ hX hθ ρ₁ ρ₂
  obtain ⟨r, B, hB⟩ := hθ.2
  refine ⟨max ((((i + 1) * r : ℕ) : ℝ) + i - ρ₁) ((((l + 1) * r : ℕ) : ℝ) + l - ρ₂), fun σ₁ σ₂ h1 h2 e₁ e₂ => ?_⟩
  have t1 : (((i + 1) * r : ℕ) : ℝ) ≤ σ₁ + ρ₁ - i := by have := (le_max_left _ _).trans h1; linarith
  have t2 : (((l + 1) * r : ℕ) : ℝ) ≤ σ₂ + ρ₂ - l := by have := (le_max_right _ _).trans h2; linarith
  obtain ⟨K₁, A₁, hK₁, b₁⟩ := one (𝕜 := 𝕜) i ((i + 1) * r) _ t1
  obtain ⟨K₂, A₂, hK₂, b₂⟩ := one (𝕜 := 𝕜) l ((l + 1) * r) _ t2
  obtain ⟨C, hC⟩ := hX.2 (A₁ + A₂ + (Module.finrank ℝ (Mx i 𝕜 × Mx l 𝕜) + 1))
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  have := sc (𝕜 := 𝕜) (n := i)
  have := sc (𝕜 := 𝕜) (n := l)
  have hmd : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
  refine fin μ _ ?_ (|B| * ((i ! : ℝ) * (l ! : ℝ)) ^ r * K₁ * K₂ * C) (fun m₁ m₂ => ?_) (by positivity)
  · refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact (hX.1.comp ((show Continuous fun x : GL (Fin i) 𝕜 => (x.val : Mx i 𝕜) from Units.continuous_val).comp continuous_fst |>.prodMk
        ((show Continuous fun x : GL (Fin l) 𝕜 => (x.val : Mx l 𝕜) from Units.continuous_val).comp continuous_snd))).measurable
    · have c1 : Continuous fun m : GL (Fin i) 𝕜 => if e₁ then m⁻¹ else m := by cases e₁ <;> simp <;> fun_prop
      have c2 : Continuous fun m : GL (Fin l) 𝕜 => if e₂ then m⁻¹ else m := by cases e₂ <;> simp <;> fun_prop
      exact (hθ.1.comp ((c1.comp continuous_fst).prodMk (c2.comp continuous_snd))).measurable
    · exact Complex.measurable_ofReal.comp
        ((((hmd.comp (Units.continuous_val.comp detUnit_continuous)).comp continuous_fst).measurable.pow_const _).mul
        (((hmd.comp (Units.continuous_val.comp detUnit_continuous)).comp continuous_snd).measurable.pow_const _))
  · have u1 : 0 < md (dt m₁).val := pow_pos (norm_pos_iff.2 (dt m₁).ne_zero) _
    have u2 : 0 < md (dt m₂).val := pow_pos (norm_pos_iff.2 (dt m₂).ne_zero) _
    have n1 := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.bn m₁
    have n2 := GeneralLinearForms.Proofs₂.DeterminantAdjugateBound.bn m₂
    have q1 : ‖(fun a b => m₁.val a b : Mx i 𝕜)‖ ≤ ‖((fun a b => m₁.val a b : Mx i 𝕜), (fun a b => m₂.val a b : Mx l 𝕜))‖ :=
      norm_fst_le (_, _)
    have q2 : ‖(fun a b => m₂.val a b : Mx l 𝕜)‖ ≤ ‖((fun a b => m₁.val a b : Mx i 𝕜), (fun a b => m₂.val a b : Mx l 𝕜))‖ :=
      norm_snd_le (_, _)
    have hc := hC ((fun a b => m₁.val a b : Mx i 𝕜), (fun a b => m₂.val a b : Mx l 𝕜))
    have y1 : 1 ≤ (1 + ‖(fun a b => m₁.val a b : Mx i 𝕜)‖) * (1 + (md (dt m₁).val)⁻¹) :=
      one_le_mul_of_one_le_of_one_le (by simp) (by simp [u1.le])
    have y2 : 1 ≤ (1 + ‖(fun a b => m₂.val a b : Mx l 𝕜)‖) * (1 + (md (dt m₂).val)⁻¹) :=
      one_le_mul_of_one_le_of_one_le (by simp) (by simp [u2.le])
    have f1 : (1 : ℝ) ≤ (i ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos i)
    have f2 : (1 : ℝ) ≤ (l ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos l)
    have bb1 := b₁ m₁
    have bb2 := b₂ m₂
    generalize (1 + ‖(fun a b => m₁.val a b : Mx i 𝕜)‖) * (1 + (md (dt m₁).val)⁻¹) = Y₁ at *
    generalize (1 + ‖(fun a b => m₂.val a b : Mx l 𝕜)‖) * (1 + (md (dt m₂).val)⁻¹) = Y₂ at *
    have c1 : 1 ≤ (i ! : ℝ) * Y₁ ^ (i + 1) := one_le_mul_of_one_le_of_one_le f1 (one_le_pow₀ y1)
    have c2 : 1 ≤ (l ! : ℝ) * Y₂ ^ (l + 1) := one_le_mul_of_one_le_of_one_le f2 (one_le_pow₀ y2)
    have hth := hB (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂) (((i ! : ℝ) * Y₁ ^ (i + 1)) * ((l ! : ℝ) * Y₂ ^ (l + 1)))
      (one_le_mul_of_one_le_of_one_le c1 c2)
      (bn_ite_inv (entryBound_of_le (le_mul_of_one_le_right (by linarith) c2) n1) e₁)
      (bn_ite_inv (entryBound_of_le (le_mul_of_one_le_left (by linarith) c1) n2) e₂)
    have hth' : ‖θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂)‖ ≤
        |B| * ((i ! : ℝ) * (l ! : ℝ)) ^ r * (Y₁ ^ ((i + 1) * r) * Y₂ ^ ((l + 1) * r)) := by
      refine hth.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)).trans (le_of_eq ?_))
      simp only [mul_pow, ← pow_mul]; ring
    have hn : ‖X (m₁.val, m₂.val) * θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂) *
        ((md (dt m₁).val ^ (σ₁ + ρ₁) * md (dt m₂).val ^ (σ₂ + ρ₂) : ℝ) : ℂ)‖ =
        ‖X (m₁.val, m₂.val)‖ * ‖θ (if e₁ then m₁⁻¹ else m₁) (if e₂ then m₂⁻¹ else m₂)‖ *
          (md (dt m₁).val ^ (σ₁ + ρ₁) * md (dt m₂).val ^ (σ₂ + ρ₂)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hn]
    exact comb u1 u2 (norm_nonneg _) (by positivity) (by positivity) (by positivity) hth' bb1 bb2
      (by positivity) (by linarith) (by positivity) (by linarith) (by simp) hK₁ hK₂ hc

end GeneralLinearForms.Proofs₂.FunctionalEquationDoubleIntegrability
