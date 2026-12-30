import Gln.Functoriality.SmallRank.LFunctions.Hecke.PoissonSummation
set_option autoImplicit false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def TranslateDifference (a : E) (φ : E → ℂ) : E → ℂ := fun l => φ l - φ (l + a)

def cf (b : Module.Basis ι ℝ E) (μ : Measure E) (k : ι → ℤ) (φ : E → ℂ) : ℂ :=
  ∫ l, φ l * ClassFieldsTheory.Th.ch k (b.equivFun l) ∂μ

lemma character_shift_half_period [DecidableEq ι] (b : Module.Basis ι ℝ E) (k : ι → ℤ) (i : ι) (hk : k i ≠ 0) (l : E) :
    ClassFieldsTheory.Th.ch k (b.equivFun (l + (1 / (2 * k i) : ℝ) • b i)) = - ClassFieldsTheory.Th.ch k (b.equivFun l) := by
  unfold ClassFieldsTheory.Th.ch
  have hs : (∑ j, (k j : ℝ) * b.equivFun (l + (1 / (2 * k i) : ℝ) • b i) j) =
      (∑ j, (k j : ℝ) * b.equivFun l j) + 1/2 := by
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : (k i : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
  have h2 : cexp (2 * (Real.pi : ℂ) * I * ((1/2 : ℝ) : ℂ)) = -1 := by
    rw [show (2 * (Real.pi : ℂ) * I * ((1/2 : ℝ) : ℂ)) = Real.pi * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [hs, ofReal_add, mul_add, Complex.exp_add, h2]
  ring

lemma integrable_mul_character₂ (b : Module.Basis ι ℝ E) (μ : Measure E) (k : ι → ℤ) {φ : E → ℂ} (hφ : Integrable φ μ) :
    Integrable (fun l => φ l * ClassFieldsTheory.Th.ch k (b.equivFun l)) μ := by
  have := Module.Finite.of_basis b
  have hc : Continuous fun l => ClassFieldsTheory.Th.ch k (b.equivFun l) := (ClassFieldsTheory.Th.continuous_torusChar k).comp b.equivFunL.continuous
  refine Integrable.mono' hφ.norm (hφ.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    (ae_of_all _ fun l => ?_)
  rw [norm_mul, ClassFieldsTheory.Th.norm_torusChar, mul_one]

lemma cf_Dl_eq_two_mul [DecidableEq ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddRightInvariant] (k : ι → ℤ) (i : ι)
    (hk : k i ≠ 0) {φ : E → ℂ} (hφ : Integrable φ μ) :
    cf b μ k (TranslateDifference ((1 / (2 * k i) : ℝ) • b i) φ) = 2 * cf b μ k φ := by
  set a : E := (1 / (2 * k i) : ℝ) • b i with ha
  have h1 := integrable_mul_character₂ b μ k hφ
  have h2 := integrable_mul_character₂ b μ k (hφ.comp_add_right a)
  have key := integral_add_right_eq_self (μ := μ) (fun l => φ l * ClassFieldsTheory.Th.ch k (b.equivFun (l - a))) a
  have e : ∫ l, φ (l + a) * ClassFieldsTheory.Th.ch k (b.equivFun l) ∂μ = -∫ l, φ l * ClassFieldsTheory.Th.ch k (b.equivFun l) ∂μ := by
    calc ∫ l, φ (l + a) * ClassFieldsTheory.Th.ch k (b.equivFun l) ∂μ
        = ∫ l, φ (l + a) * ClassFieldsTheory.Th.ch k (b.equivFun (l + a - a)) ∂μ := by simp_rw [add_sub_cancel_right]
      _ = ∫ l, φ l * ClassFieldsTheory.Th.ch k (b.equivFun (l - a)) ∂μ := key
      _ = -∫ l, φ l * ClassFieldsTheory.Th.ch k (b.equivFun l) ∂μ := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun l => ?_)
        have := character_shift_half_period b k i hk (l - a)
        rw [← ha, sub_add_cancel] at this
        simp only [this]; ring
  unfold cf TranslateDifference
  simp only [sub_mul]
  rw [integral_sub h1 h2, e]
  ring

lemma fourierCoeff_iterate_translateDifference [DecidableEq ι] (b : Module.Basis ι ℝ E) (μ : Measure E) [μ.IsAddRightInvariant] (k : ι → ℤ) (i : ι)
    (hk : k i ≠ 0) {φ : E → ℂ} (hφ : Integrable φ μ) (N : ℕ) :
    Integrable ((TranslateDifference ((1 / (2 * k i) : ℝ) • b i))^[N] φ) μ ∧
      cf b μ k ((TranslateDifference ((1 / (2 * k i) : ℝ) • b i))^[N] φ) = 2 ^ N * cf b μ k φ := by
  induction N with
  | zero => exact ⟨hφ, by simp⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.sub (ih.1.comp_add_right _), ?_⟩
    rw [cf_Dl_eq_two_mul b μ k i hk ih.1, ih.2]
    ring

end ArtinGaloisProofs.ThetaPoissonAsymptotics
