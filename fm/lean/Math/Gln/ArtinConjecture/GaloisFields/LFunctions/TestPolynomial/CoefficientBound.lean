import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.AsaiBounded
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis

theorem q_pos {F : Type} [Field F] [NumberField F] (w : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q w := by
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem T_pos (e : ℕ) : 0 < Tw.T e := by
  unfold Tower.T
  exact Finset.prod_pos fun w _ => pow_pos (q_pos w) e

theorem X_pos (e : ℕ) : 0 < Tw.X e := by
  unfold Tower.X
  exact pow_pos (T_pos Tw e) _

theorem bd_apply {m : ℕ} (π : Fin m → Form k) (u : Fin m → ℂ) (p : (base T).P) :
    bd T Tw n gc π u p = ∑ a, (W0 T Tw n gc).dat (π a) p * (nm p : ℂ) ^ (-(u a)) := by
  simp [bd, Finset.sum_apply, sh]

theorem bd_norm (hq : ∀ p : (base T).P, 1 ≤ nm p) {m : ℕ} (π : Fin m → Form k) (K₁ : ℝ)
    (hK : ∀ a p, ‖(base T).dat (π a) p‖ ≤ K₁) (hK0 : 0 ≤ K₁)
    (u : Fin m → ℂ) (hu : ∀ a, (u a).re = 2) (p : (base T).P) :
    ‖bd T Tw n gc π u p‖ ≤ m * K₁ * ((nm p : ℝ) ^ 2)⁻¹ := by
  rw [bd_apply]
  refine (norm_sum_le _ _).trans ?_
  have hpos : 0 < nm p := hq p
  calc ∑ a, ‖(W0 T Tw n gc).dat (π a) p * (nm p : ℂ) ^ (-(u a))‖ ≤ ∑ a : Fin m, K₁ * ((nm p : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul, norm_natCast_cpow_of_pos hpos]
        have e : (-(u a)).re = -2 := by simp [hu a]
        rw [e, Real.rpow_neg (by positivity)]
        refine mul_le_mul ?_ (by norm_num) (by positivity) hK0
        show ‖off (PlacesOfRealSubfield Tw) ((base T).dat (π a)) p‖ ≤ K₁
        unfold off
        split_ifs
        · simpa using hK0
        · exact hK a p
    _ = m * K₁ * ((nm p : ℝ) ^ 2)⁻¹ := by simp [Finset.sum_const]; ring

end ArtinGaloisProofs.a12_s12
