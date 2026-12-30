import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.WeightBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem norm_testFunction_le (hax : HasBoundedNormMultiplicity (places k)) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (K₁ : ℝ)
    (hK : ∀ a p, ‖(base T).dat (π a) p‖ ≤ K₁) (hK0 : 0 ≤ K₁) (ce : Fin m → ℝ) (hce : ∀ a, 0 < ce a)
    (hlow : ∀ a (u : ℂ), u.re = 2 → ce a ≤ ‖eps Tw i (π a) u‖) (CA : ℝ)
    (hCA : ∀ t : Fin m → ℝ, ‖Apm 1 (bd T Tw n gc π (line 2 t))‖ ≤ CA) (Y : ℝ) (hY : 0 < Y)
    (g : (W0 T Tw n gc).K) :
    ‖testPolynomial T Tw n gc i π x Y g‖ ≤ ‖((2 * Real.pi : ℂ) ^ m)⁻¹‖ *
      (Real.exp (((W0 T Tw n gc).N + 1 + 1) * (1 + ∑' p : (base T).P, m * K₁ * ((nm p : ℝ) ^ 2)⁻¹) ^ 2) *
        ((∫ t, ‖g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖) *
          ((∏ a, ce a)⁻¹ * CA))) := by
  set Cc := Real.exp (((W0 T Tw n gc).N + 1 + 1) * (1 + ∑' p : (base T).P, m * K₁ * ((nm p : ℝ) ^ 2)⁻¹) ^ 2)
  set Kc := (∏ a, ce a)⁻¹ * CA
  have hCA0 : 0 ≤ CA := (norm_nonneg _).trans (hCA 0)
  have hKc : 0 ≤ Kc := mul_nonneg (inv_nonneg.2 (Finset.prod_nonneg fun a _ => (hce a).le)) hCA0
  unfold testPolynomial
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun t : Fin m → ℝ => Cc * (‖g0 x (line 2 t) *
      ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖ * Kc)) :=
    ((F1_int π x).norm.mul_const Kc).const_mul Cc
  calc ∫ t, ‖wt T Tw n gc i π x (line 2 t) *
        cut (QuadraticExpSeries (fun p => fun h => (W0 T Tw n gc).x i p h)) (bd T Tw n gc π (line 2 t)) Y g‖
      ≤ ∫ t, Cc * (‖g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖ * Kc) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hI
          (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, mul_comm Cc]
        exact mul_le_mul (wt_bound T Tw n gc i π x ce hce hlow CA hCA t)
          (norm_weight_le_exp T Tw n gc hax i π K₁ hK hK0 Y hY t g) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) hKc)
    _ = Cc * ((∫ t, ‖g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖) * Kc) := by
        rw [integral_const_mul, integral_mul_const]

end ArtinGaloisProofs.a12_s12
