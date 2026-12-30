import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InducedCoefficientDecay
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4b
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem phi_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (θ : ℝ)
    (hθ : ∀ (w : RamanujanSelberg.Pl K) (a : Multiset ℂ), RamanujanSelberg.Sat w T.B.φ a → ∀ z ∈ a, ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ θ) :
    ∃ Kφ : ℝ, 0 ≤ Kφ ∧ ∀ p : (places k).P, ‖(base T).φ p‖ ≤ Kφ * (nm p : ℝ) ^ (-(1 / 2 - θ)) := by
  let _ := ArtinGalois.alg (hS.le1.trans hS.le2)
  refine ⟨T.B.n * Module.finrank k K, by positivity, fun p => ?_⟩
  have hnn : (0 : ℝ) ≤ T.B.n * Module.finrank k K * (nm p : ℝ) ^ (-(1 / 2 - θ)) := by positivity
  show ‖(if wOf p ∈ T.Sig then 0 else T.φd (wOf p) (deg p) /
      (Real.sqrt (deg p * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ))‖ ≤ _
  split_ifs with hs
  · simpa using hnn
  set N : ℝ := (Ideal.absNorm (wOf p).asIdeal : ℝ) with hN
  have hN1 : 1 ≤ N := by
    have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm (wOf p); rw [hN]; exact_mod_cast (by omega : 1 ≤ Ideal.absNorm (wOf p).asIdeal)
  have hm : 1 ≤ deg p := p.1.2.2.pos
  have hm' : (1 : ℝ) ≤ deg p := by exact_mod_cast hm
  set X : ℝ := N ^ deg p with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hN1
  have hX0 : 0 < X := by linarith
  have hnum : ‖T.φd (wOf p) (deg p)‖ ≤ T.B.n * Module.finrank k K * X ^ θ := by
    have h := norm_induced_formCoefficient_le (F := k) (K := K) T.B θ hθ (wOf p) (deg p)
    calc ‖T.φd (wOf p) (deg p)‖ ≤ T.B.n * (N ^ θ) ^ deg p * Module.finrank k K := h
      _ = _ := by rw [hX, ← Real.rpow_pow_comm (by linarith)]; ring
  have hden : Real.sqrt X ≤ Real.sqrt (deg p * X) := Real.sqrt_le_sqrt (by nlinarith)
  have hsq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have hnn2 : (0 : ℝ) ≤ T.B.n * Module.finrank k K * X ^ θ := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), cast_primePowerNorm_eq_absNorm_pow, ← hN, ← hX]
  calc _ ≤ T.B.n * Module.finrank k K * X ^ θ / Real.sqrt (deg p * X) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ T.B.n * Module.finrank k K * X ^ θ / Real.sqrt X := div_le_div_of_nonneg_left hnn2 hsq hden
    _ = T.B.n * Module.finrank k K * X ^ (-(1 / 2 - θ)) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hX0]
        congr 2; ring

end ArtinGaloisProofs.a4b
