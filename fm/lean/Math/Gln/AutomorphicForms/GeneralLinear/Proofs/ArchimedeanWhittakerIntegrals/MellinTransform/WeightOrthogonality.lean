import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.LogarithmicCoordinates

open Filter Complex MeasureTheory Set
open scoped Topology Real

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem Jeq (E : ℂ → ℂ) (σ u : ℝ) : ∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * u) =
    exp (σ * u) * RealLineFourierIntegral (fun y : ℝ => E (σ + y * I)) u := by
  rw [RealLineFourierIntegral, ← integral_const_mul]
  congr 1; ext y
  rw [add_mul, exp_add]; ring

theorem g_int (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2)) (σ : ℝ) :
    Continuous (fun y : ℝ => E (σ + y * I)) ∧ Integrable (fun y : ℝ => E (σ + y * I)) := by
  have hc : Continuous (fun y : ℝ => E (σ + y * I)) := hE.continuous.comp (by fun_prop)
  refine ⟨hc, ?_⟩
  obtain ⟨C, hC⟩ := hb σ σ
  refine Integrable.mono' (g := fun y => C * Real.exp (-(1 / 2) * y ^ 2)) ?_ hc.aestronglyMeasurable ?_
  · exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul C
  · refine Eventually.of_forall fun y => ?_
    have := hC (σ + y * I) (by simp) (by simp)
    refine this.trans (le_of_eq ?_)
    congr 2; simp; ring

theorem exists_md_eq_exp (𝕜 : Type) [RCLike 𝕜] (u : ℝ) : ∃ t : 𝕜ˣ, md t.val = Real.exp u := by
  have hd : 0 < dd 𝕜 := Module.finrank_pos
  have hne : ((Real.exp (u / dd 𝕜) : ℝ) : 𝕜) ≠ 0 := by
    simp [Real.exp_ne_zero]
  refine ⟨Units.mk0 _ hne, ?_⟩
  simp only [md, Units.val_mk0, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
  rw [← Real.exp_nat_mul]
  congr 1
  have : (dd 𝕜 : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

theorem core {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ : Measure 𝕜) (hch : ModulusCharacterKernelRules) (c : ℝ)
    (hp : ∀ (i : ℤ) (F : ℝ → ℂ), UnitsIntegral μ (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) =
      (if wt 𝕜 i = 0 then c * ∫ r in Ioi (0 : ℝ), F r / r else 0))
    (E : ℂ → ℂ) (hE : Differentiable ℂ E)
    (hb : ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖E s‖ ≤ C * Real.exp (-s.im ^ 2 / 2))
    (k : 𝕜ˣ → ℂ) (i : ℤ) (hk : IsRapidDecayAtZeroAndInfinity k)
    (hs : ∀ (σ : ℝ) (t : 𝕜ˣ), k t = ch (i, 0) t * ∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * Real.log (md t.val)))
    (j : ℤ) (s : ℂ) : UnitsMellinTransform μ k (j, s) = if wt 𝕜 (i - j) = 0 then ((2 * π * c : ℝ) : ℂ) * E s else 0 := by
  obtain ⟨-, -, -, hx, hadd, -, -, -⟩ := hch 𝕜
  set σ := s.re with hσ
  set τ := s.im with hτ
  have hsd : s = σ + τ * I := (re_add_im s).symm
  set g : ℝ → ℂ := fun y => E (σ + y * I) with hg
  obtain ⟨gc, gi⟩ := g_int E hE hb σ
  obtain ⟨C1, h1⟩ := hk.2 (σ - 1)
  obtain ⟨C2, h2⟩ := hk.2 (σ + 1)
  have hnk : ∀ (u : ℝ) (t : 𝕜ˣ), md t.val = Real.exp u → ‖RealLineFourierIntegral g u‖ = Real.exp (-(σ * u)) * ‖k t‖ := by
    intro u t ht
    rw [hs σ t, ht, Real.log_exp, Jeq, norm_mul, norm_mul, ((hx (i, 0)).2.2 t t).2.2.2.2.1]
    simp only [zero_re, Real.rpow_zero, one_mul]
    have : ‖exp ((σ : ℂ) * u)‖ = Real.exp (σ * u) := by
      rw [← ofReal_mul, ← ofReal_exp, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [this, ← mul_assoc, ← Real.exp_add]; simp; rfl
  have hbd : ∀ u, ‖RealLineFourierIntegral g u‖ ≤ max C1 C2 * Real.exp (-|u|) := by
    intro u
    obtain ⟨t, ht⟩ := exists_md_eq_exp 𝕜 u
    rw [hnk u t ht]
    rcases le_total 0 u with hu | hu
    · have := h1 t
      rw [ht, ← Real.exp_mul] at this
      calc _ ≤ Real.exp (-(σ * u)) * (C1 * Real.exp (u * (σ - 1))) := by gcongr
        _ = C1 * Real.exp (-|u|) := by
          rw [abs_of_nonneg hu, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have := h2 t
      rw [ht, ← Real.exp_mul] at this
      calc _ ≤ Real.exp (-(σ * u)) * (C2 * Real.exp (u * (σ + 1))) := by gcongr
        _ = C2 * Real.exp (-|u|) := by
          rw [abs_of_nonpos hu, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  have hinv := inv g gc gi _ hbd τ
  set F : ℝ → ℂ := fun r => (∫ y : ℝ, E (σ + y * I) * exp ((σ + y * I) * Real.log r)) / exp (s * Real.log r) with hF
  have hfun : (fun t : 𝕜ˣ => k t / ch (j, s) t) = fun t => ch (i - j, 0) t * F (md t.val) := by
    funext t
    have e1 : ((i - j, 0) : CharacterEntry) = (i, 0) + -(j, 0) := by ext <;> simp [sub_eq_add_neg]
    rw [e1, hadd, ((hx (j, 0)).2.2 t t).2.2.2.1, ((hx (j, s)).2.2 t t).2.2.2.2.2, hs σ t, hF]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [UnitsMellinTransform, hfun, hp]
  split_ifs with hw
  · rw [cov]
    have : ∀ u : ℝ, F (Real.exp u) = RealLineFourierIntegral g u * exp (-(τ * I * u)) := by
      intro u
      rw [hF]; simp only [Real.log_exp]
      rw [Jeq, div_eq_mul_inv, ← exp_neg, mul_right_comm, ← exp_add, mul_comm]
      congr 2
      rw [hsd]; ring
    simp_rw [this]
    rw [hinv, hg]
    simp only
    rw [← hsd]; push_cast; ring
  · rfl

end GeneralLinearForms.Proofs₂.ArchimedeanMellinTransform
