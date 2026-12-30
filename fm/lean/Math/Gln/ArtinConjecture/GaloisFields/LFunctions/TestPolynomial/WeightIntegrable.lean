import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.CoefficientBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem line_re {m : ℕ} (t : Fin m → ℝ) (a : Fin m) : (line 2 t a).re = 2 := by simp [line]

theorem integ (hax : HasBoundedNormMultiplicity (places k)) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (K₁ : ℝ)
    (hK : ∀ a p, ‖(base T).dat (π a) p‖ ≤ K₁) (hK0 : 0 ≤ K₁)
    (heps : ∀ a, Continuous (eps Tw i (π a)) ∧ ∃ c > (0 : ℝ), ∀ u : ℂ, u.re = 2 → c ≤ ‖eps Tw i (π a) u‖)
    (c0 : ℂ) (μ : (base T).P →₀ ℕ) :
    Integrable (fun t : Fin m → ℝ => wt T Tw n gc i π x (line 2 t) * (c0 * mono (bd T Tw n gc π (line 2 t)) μ)) := by
  have hq : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  set Mj : (base T).P → ℝ := fun p => m * K₁ * ((nm p : ℝ) ^ 2)⁻¹ with hMj
  have hMj0 : ∀ p, 0 ≤ Mj p := fun p => by positivity
  have hMx : ∀ p, Mj p ≤ m * K₁ := fun p => by
    have h1 : (1 : ℝ) ≤ (nm p : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq p)
    have h2 : ((nm p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : (0 : ℝ) ≤ m * K₁ := by positivity
    calc Mj p = m * K₁ * ((nm p : ℝ) ^ 2)⁻¹ := rfl
      _ ≤ m * K₁ * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ = m * K₁ := mul_one _
  have hMs : Summable Mj := (summable_inv_primeNorm_sq hax).mul_left _
  have hb : ∀ (t : Fin m → ℝ) p, ‖bd T Tw n gc π (line 2 t) p‖ ≤ Mj p := fun t p =>
    bd_norm T Tw n gc hq π K₁ hK hK0 _ (line_re t) p
  have hA : ∀ p, Continuous fun t : Fin m → ℝ => bd T Tw n gc π (line 2 t) p := by
    intro p
    simp only [bd_apply]
    refine continuous_finsetSum _ fun a _ => Continuous.mul continuous_const ?_
    refine Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast (ne_of_gt (hq p : 0 < nm p))))
    unfold line
    fun_prop
  obtain ⟨hAc, CA, hCA⟩ := asaiProduct_continuous_and_bounded (fun t : Fin m → ℝ => bd T Tw n gc π (line 2 t)) Mj (m * K₁) hA hMs hMj0 hb hMx 1
  choose ce hce hlow using fun a => (heps a).2
  have hne : ∀ t : Fin m → ℝ, ∏ a, eps Tw i (π a) (line 2 t a) ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.2 fun a _ h => by
      have := hlow a _ (line_re t a)
      rw [h, norm_zero] at this
      exact absurd this (not_le.2 (hce a))
  have hEc : Continuous fun t : Fin m → ℝ => ∏ a, eps Tw i (π a) (line 2 t a) :=
    continuous_finsetProd _ fun a _ => (heps a).1.comp (by unfold line; fun_prop)
  have hmono : Continuous fun t : Fin m → ℝ => mono (bd T Tw n gc π (line 2 t)) μ := by
    unfold mono Finsupp.prod
    exact continuous_finsetProd _ fun p _ => (hA p).pow _
  have key : (fun t : Fin m → ℝ => wt T Tw n gc i π x (line 2 t) * (c0 * mono (bd T Tw n gc π (line 2 t)) μ)) =
      fun t => (g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)) *
        ((∏ a, eps Tw i (π a) (line 2 t a))⁻¹ * Apm 1 (bd T Tw n gc π (line 2 t)) *
          (c0 * mono (bd T Tw n gc π (line 2 t)) μ)) := by
    funext t; unfold wt; ring
  rw [key]
  refine (F1_int π x).mul_bdd (c := (∏ a, ce a)⁻¹ * CA * (‖c0‖ * μ.prod fun p k => Mj p ^ k)) ?_ ?_
  · exact (((hEc.inv₀ hne).mul hAc).mul (continuous_const.mul hmono)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_mul, norm_mul]
    have e1 : ‖(∏ a, eps Tw i (π a) (line 2 t a))⁻¹‖ ≤ (∏ a, ce a)⁻¹ := by
      rw [norm_inv, norm_prod]
      exact inv_anti₀ (Finset.prod_pos fun a _ => hce a)
        (Finset.prod_le_prod₀ (fun a _ => (hce a).le) fun a _ => hlow a _ (line_re t a))
    have e2 : ‖mono (bd T Tw n gc π (line 2 t)) μ‖ ≤ μ.prod fun p k => Mj p ^ k := by
      unfold mono Finsupp.prod
      rw [norm_prod]
      refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb t p) _
    have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA t)
    have hce0 : 0 ≤ (∏ a, ce a)⁻¹ := inv_nonneg.2 (Finset.prod_nonneg fun a _ => (hce a).le)
    exact mul_le_mul (mul_le_mul e1 (hCA t) (norm_nonneg _) hce0) (mul_le_mul_of_nonneg_left e2 (norm_nonneg _))
      (by positivity) (mul_nonneg hce0 hCA0)

end ArtinGaloisProofs.a12_s12
