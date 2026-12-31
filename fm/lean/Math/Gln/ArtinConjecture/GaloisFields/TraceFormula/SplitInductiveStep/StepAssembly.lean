import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitInductiveStep.AveragedTestFunctions
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitOrbitStepPositive
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem split_two_mul_delta_ne_zero {G : Glob F k} (Q : QS G) : (2 : Q.x.K) * Q.dv ≠ 0 := by
  have e : (2 : Q.x.K) * Q.dv = algebraMap k Q.x.K (2 * G.δ) := by
    rw [map_mul, map_ofNat]; rfl
  rw [e]
  exact (map_ne_zero _).2 (mul_ne_zero two_ne_zero G.δne)

theorem norm_c {G : Glob F k} (Q : QS G) (e : ℤ) :
    ‖algebraMap k Q.x.K ((2 * G.δ) ^ e)‖ * ‖algebraMap k Q.x.K (G.c.σ ((2 * G.δ) ^ e))‖ =
      ‖(2 : Q.x.K) * Q.dv‖ ^ e * ‖(2 : Q.x.K) * Q.dv‖ ^ e := by
  have e1 : algebraMap k Q.x.K ((2 * G.δ) ^ e) = ((2 : Q.x.K) * Q.dv) ^ e := by
    rw [map_zpow₀, map_mul, map_ofNat]; rfl
  have e2 : algebraMap k Q.x.K (G.c.σ ((2 * G.δ) ^ e)) = (-((2 : Q.x.K) * Q.dv)) ^ e := by
    rw [map_zpow₀, map_mul, map_ofNat, G.δσ, map_zpow₀, map_mul, map_neg, map_ofNat, mul_neg]; rfl
  rw [e1, e2, norm_zpow, norm_zpow, norm_neg]

theorem const_eq {G : Glob F k} (Q : QS G) (n r j : ℕ) (hjn : j < n) (hl : n < j + r) (e₁ e₂ : ℤ) (A : ℝ) :
    ((‖algebraMap k Q.x.K ((2 * G.δ) ^ ((r : ℤ) + e₁ - e₂))‖ *
        ‖algebraMap k Q.x.K (G.c.σ ((2 * G.δ) ^ ((r : ℤ) + e₁ - e₂)))‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        (A : ℂ) * ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e₂ : ℝ) - (j + r - n : ℕ) / 2) : ℝ) : ℂ) =
      (A : ℂ) * ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e₁ : ℝ) + (r + n - j : ℕ) / 2) : ℝ) : ℂ) := by
  set x : ℝ := ‖(2 : Q.x.K) * Q.dv‖ with hx
  have hx0 : 0 < x := norm_pos_iff.2 (split_two_mul_delta_ne_zero Q)
  rw [norm_c Q]
  have s : ((x ^ ((r : ℤ) + e₁ - e₂) * x ^ ((r : ℤ) + e₁ - e₂) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((x ^ ((r : ℤ) + e₁ - e₂) : ℝ) : ℂ) := by
    have h0 : (0 : ℝ) ≤ x ^ ((r : ℤ) + e₁ - e₂) * x ^ ((r : ℤ) + e₁ - e₂) := by positivity
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h0, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul_self (by positivity)]
  rw [s]
  have e : x ^ ((r : ℤ) + e₁ - e₂) * x ^ ((e₂ : ℝ) - (j + r - n : ℕ) / 2) = x ^ ((e₁ : ℝ) + (r + n - j : ℕ) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hx0]
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [mul_comm _ (A : ℂ), mul_assoc, ← Complex.ofReal_mul, e]

theorem assemble (hR : RedRSt (F := F) (k := k)) (hL : RedLSt (F := F) (k := k)) (hC : RedCSt (F := F) (k := k))
    (hI : SplitOrbitalIntegrable (F := F) (k := k)) (hJ : SplitOrbitalJointIntegrable (F := F) (k := k)) : SplitFactoredStepPos (F := F) (k := k) := by
  intro G m r' h2r Q a εf rr _ hD _ j hrj hjm hP
  obtain ⟨e₁, eL⟩ := hL hI hJ G Q (m + 1) (r' + 1) j h2r (Nat.succ_pos r') (by omega) hjm hP hD
  obtain ⟨e₂, eC⟩ := hC hI hJ G Q (m + 1) (r' + 1) j h2r (Nat.succ_pos r') (by omega) hjm hP hD
  refine ⟨Units.mk0 ((2 * G.δ) ^ (((r' + 1 : ℕ) : ℤ) + e₁ - e₂)) (zpow_ne_zero _ (mul_ne_zero two_ne_zero G.δne)), ?_⟩
  intro ω Φ hΦ η h1 h2 g₁ g₂
  have hh : j - 1 + (r' + 1) - (m + 1) + 1 + 1 = j + (r' + 1) - (m + 1) + 1 := by omega
  have eL := eL ω Φ hΦ η h1 h2 g₁ g₂ hh
  have eR := hR hI hJ G Q (m + 1) (r' + 1) j h2r (Nat.succ_pos r') (by omega) hjm hP hD ω Φ hΦ η h1 h2 g₁ g₂
  have eC := eC ω Φ hΦ η h1 h2 g₁ g₂ hh
  show Q.FactoredOrbitalIntegral (m + 1) (r' + 1) (j - 1) (PhiEta Q (m + 1) (r' + 1) j Φ η) g₁.val g₂.val =
    _ * _ * Q.FactoredOrbitalIntegral (m + 1) (r' + 1) j (PhiEtaP Q (m + 1) (r' + 1) j Φ η) g₁.val g₂.val
  unfold QS.FactoredOrbitalIntegral
  simp_rw [eL, eR]
  simp_rw [mul_assoc _ _ (conj (Q.splitUnipotentCharacter _))]
  rw [integral_const_mul, eC, ← mul_assoc]
  congr 1
  rw [Units.val_mk0]
  exact (const_eq Q (m + 1) (r' + 1) j hjm hP e₁ e₂ (‖g₁.val.det‖ * ‖g₂.val.det‖)).symm

end ArtinGaloisProofs.SplitOrbitStepPositive
