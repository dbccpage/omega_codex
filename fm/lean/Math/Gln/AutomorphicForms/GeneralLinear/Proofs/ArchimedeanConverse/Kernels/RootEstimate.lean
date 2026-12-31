import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.DecayInequality

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelRapidDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse

variable {n : ℕ}
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

variable (ν : Measure (GL (Fin n) ℝ)) {W κ : GL (Fin n) ℝ → ℂ} {C c : ℝ} {r : ℕ}

lemma key [ν.IsMulLeftInvariant] (hc0 : c ≠ 0) (hc : Continuous W) (hW : ∀ x, ‖W x‖ ≤ C * bn x ^ r) (hm : Measurable κ)
    (hK : Integrable (fun x => κ x * (bn x ^ r : ℝ)) ν)
    (hU : ∀ u x, Uni u → W (u * x) = ek (c * sup 0 u) * W x) (N : ℕ) (CN : ℝ)
    (hD : ∀ y : GL (Fin n) ℝ, (∀ i j, ‖(y.val - 1) i j‖ ≤ 1 / (2 * n)) → Integrable (fun x => IteratedDifference₄ κ N y x * (bn x ^ r : ℝ)) ν ∧
      ∫ x, ‖IteratedDifference₄ κ N y x‖ * bn x ^ r ∂ν ≤ CN * (∑ i, ∑ j, ‖(y.val - 1) i j‖) ^ N)
    (t : Fin n → ℝˣ) (h : GL (Fin n) ℝ) (D : ℝ) (hh : HasEntriesBoundedBy D h) (i : Fin n) (hi : i.val + 1 < n) :
    ‖RightConvolution₇ ν W κ (dg t * h)‖ * (1 + ‖(rt t i).val‖) ^ N ≤
      C * bn (dg t * h) ^ r * (|CN| + ∫ x, ‖κ x‖ * bn x ^ r ∂ν) * (2 + (n : ℝ) ^ 2 * D ^ 2 / |c|) ^ N := by
  set p := dg t * h with hp
  set β := (rt t i).val with hβ
  set I0 := ∫ x, ‖κ x‖ * bn x ^ r ∂ν with hI0
  have hβ0 : β ≠ 0 := (rt t i).ne_zero
  have hC := C_nn hW
  have hP : 0 ≤ C * bn p ^ r := mul_nonneg hC (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
  have hI : 0 ≤ I0 := integral_nonneg fun x => mul_nonneg (norm_nonneg _) (pow_nonneg (le_trans zero_le_one (groupNorm_ge_one _)) _)
  have hγ : 0 < |c| := abs_pos.mpr hc0
  have hn : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hh i i).1
  have ha : ‖RightConvolution₇ ν W κ p‖ ≤ C * bn p ^ r * I0 := (integrable_and_norm_integral_mul_kernel_le ν hc hW hm hK p).2
  have hq : 0 ≤ (n : ℝ) * D ^ 2 / |c| := by positivity
  have hqq : (n : ℝ) * D ^ 2 / |c| ≤ (n : ℝ) ^ 2 * D ^ 2 / |c| := by
    apply div_le_div_of_nonneg_right _ hγ.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg D)
    nlinarith
  rcases lt_or_ge ‖β‖ (1 + n * D ^ 2 / |c|) with hs | hl
  · have h1 : (1 + ‖β‖) ^ N ≤ (2 + (n : ℝ) ^ 2 * D ^ 2 / |c|) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    have h2 : C * bn p ^ r * I0 ≤ C * bn p ^ r * (|CN| + I0) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg CN]) hP
    exact mul_le_mul (ha.trans h2) h1 (by positivity) (mul_nonneg hP (by linarith [abs_nonneg CN]))
  · set s : ℝ := 1 / (2 * c * β) with hs
    set i' : Fin n := ⟨i.val + 1, hi⟩ with hi'
    set Y := h⁻¹ * tu i i' (nx i hi) s * h with hY
    set u := tu i i' (nx i hi) (β * s) with hu
    have hσ : |s| * (2 * |c| * ‖β‖) = 1 := by
      rw [hs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul]
      have : |β| ≠ 0 := abs_ne_zero.mpr hβ0
      simp only [abs_one, abs_two]
      field_simp
    have hsc : SemiconjBy p Y u := by
      show p * Y = u * p
      rw [hp, hY, hu, ← mul_assoc (tu i i' (nx i hi) (β * s)), ← dg_mul_tu i hi t s]
      simp only [mul_assoc, mul_inv_cancel_left]
      rfl
    have huU : Uni u := uni_tu i hi _
    have hz : ek (c * sup 0 u) = -1 := by
      rw [hu, sup_zero_tu i hi, ← ek_half_eq_neg_one]; congr 1; rw [hs]; field_simp
    have hzj : ∀ j : ℕ, ∫ x, W (p * Y ^ j * x) * κ x ∂ν = (-1 : ℂ) ^ j * ∫ x, W (p * x) * κ x ∂ν := fun j => by
      have e : p * Y ^ j = u ^ j * p := hsc.pow_right j
      have := V_pow ν (κ := κ) hU u p huU j
      rw [hz] at this
      rw [e]; exact this
    have hid := diff_id ν hc hW hm hK N p Y (-1) hzj
    have hent : ∀ a b, ‖(Y.val - 1) a b‖ ≤ |s| * D ^ 2 := fun a b => by
      rw [hY, conj_ent, norm_mul, norm_mul, Real.norm_eq_abs s, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hh a i).2 (hh i' b).1 (norm_nonneg _) hD0) (abs_nonneg _)
    have hw : (n : ℝ) * D ^ 2 ≤ |c| * ‖β‖ := by
      have : (n : ℝ) * D ^ 2 / |c| ≤ ‖β‖ := by linarith
      rw [div_le_iff₀ hγ] at this; linarith
    have hsm : |s| * D ^ 2 ≤ 1 / (2 * n) := by
      rw [le_div_iff₀ (by positivity)]
      calc |s| * D ^ 2 * (2 * n) = |s| * (2 * (n * D ^ 2)) := by ring
        _ ≤ |s| * (2 * (|c| * ‖β‖)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = 1 := by rw [← hσ]; ring
    obtain ⟨hDi, hDb⟩ := hD Y fun a b => (hent a b).trans hsm
    have hS0 : 0 ≤ ∑ a, ∑ b, ‖(Y.val - 1) a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hS : ∑ a, ∑ b, ‖(Y.val - 1) a b‖ ≤ n * (n * (|s| * D ^ 2)) := by
      have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hent a b
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    have h2 : 2 ^ N * ‖RightConvolution₇ ν W κ p‖ ≤ C * bn p ^ r * (CN * (∑ a, ∑ b, ‖(Y.val - 1) a b‖) ^ N) := by
      have h3 := (integrable_and_norm_integral_mul_kernel_le ν hc hW (Df_meas hm N Y) hDi p).2
      rw [hid] at h3
      have e : (1 - (-1 : ℂ)) = 2 := by norm_num
      rw [e, norm_mul, norm_pow, Complex.norm_two] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left hDb hP)
    exact arith (norm_nonneg _) hP hI hγ (by linarith) (by linarith) hσ hS0 hS h2

end GeneralLinearForms.Proofs₂.KernelRapidDecay
