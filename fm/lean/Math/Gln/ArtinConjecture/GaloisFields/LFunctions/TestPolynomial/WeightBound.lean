import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.NormBound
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

theorem norm_weight_le_exp (hax : HasBoundedNormMultiplicity (places k)) (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (K₁ : ℝ)
    (hK : ∀ a p, ‖(base T).dat (π a) p‖ ≤ K₁) (hK0 : 0 ≤ K₁) (Y : ℝ) (hY : 0 < Y) (t : Fin m → ℝ)
    (g : (W0 T Tw n gc).K) :
    ‖cut (QuadraticExpSeries (fun p => fun h => (W0 T Tw n gc).x i p h)) (bd T Tw n gc π (line 2 t)) Y g‖ ≤
      Real.exp (((W0 T Tw n gc).N + 1 + 1) * (1 + ∑' p : (base T).P, m * K₁ * ((nm p : ℝ) ^ 2)⁻¹) ^ 2) := by
  have hq : ∀ p : (base T).P, 1 ≤ nm p := fun p => le_trans (by norm_num) (two_le_primeNorm₂ hax p)
  set F := (len_finite (B := (base T).toPlaces) hax (3 * Y)).toFinset with hFdef
  have hF : ∀ μ : (base T).P →₀ ℕ, (len μ : ℝ) < 3 * Y → μ ∈ F := fun μ h => by simpa [hFdef] using h
  have hFd : ∀ μ ∈ F, ∀ ν ≤ μ, ν ∈ F := by
    intro μ hμ ν hν
    have h1 : (len μ : ℝ) < 3 * Y := by simpa [hFdef] using hμ
    exact hF ν (lt_of_le_of_lt (by exact_mod_cast len_mono hq hν) h1)
  exact cut_bound hq (fun p => fun h => (W0 T Tw n gc).x i p h) g ((W0 T Tw n gc).N + 1) (by positivity)
    (fun p => x_bound (W0 T Tw n gc) i p g) _ (fun p => by positivity) ((summable_inv_primeNorm_sq hax).mul_left _)
    _ (fun p => bd_norm T Tw n gc hq π K₁ hK hK0 _ (line_re t) p) Y hY F hFd hF

theorem wt_bound (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (ce : Fin m → ℝ) (hce : ∀ a, 0 < ce a)
    (hlow : ∀ a (u : ℂ), u.re = 2 → ce a ≤ ‖eps Tw i (π a) u‖) (CA : ℝ)
    (hCA : ∀ t : Fin m → ℝ, ‖Apm 1 (bd T Tw n gc π (line 2 t))‖ ≤ CA) (t : Fin m → ℝ) :
    ‖wt T Tw n gc i π x (line 2 t)‖ ≤
      ‖g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)‖ *
        ((∏ a, ce a)⁻¹ * CA) := by
  have e : wt T Tw n gc i π x (line 2 t) =
      (g0 x (line 2 t) * ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then line 2 t a - line 2 t b else 1)) *
        ((∏ a, eps Tw i (π a) (line 2 t a))⁻¹ * Apm 1 (bd T Tw n gc π (line 2 t))) := by
    unfold wt; ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul]
  have e1 : ‖(∏ a, eps Tw i (π a) (line 2 t a))⁻¹‖ ≤ (∏ a, ce a)⁻¹ := by
    rw [norm_inv, norm_prod]
    exact inv_anti₀ (Finset.prod_pos fun a _ => hce a)
      (Finset.prod_le_prod₀ (fun a _ => (hce a).le) fun a _ => hlow a _ (line_re t a))
  exact mul_le_mul e1 (hCA t) (norm_nonneg _) (inv_nonneg.2 (Finset.prod_nonneg fun a _ => (hce a).le))

end ArtinGaloisProofs.a12_s12
