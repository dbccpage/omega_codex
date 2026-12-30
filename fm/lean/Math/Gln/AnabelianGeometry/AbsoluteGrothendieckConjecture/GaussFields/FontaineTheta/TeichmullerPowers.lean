import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RootSystemTilts

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]
variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

def fontaineThetaToField : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p) →+* K :=
  (ultrametricClosedUnitBallSubring K).subtype.comp (fontaineTheta (ultrametricClosedUnitBallSubring K) p)

theorem fontaineThetaToField_apply (x : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) :
    fontaineThetaToField x = ((fontaineTheta (ultrametricClosedUnitBallSubring K) p x : ultrametricClosedUnitBallSubring K) : K) := rfl

theorem norm_fontaineThetaToField_le_one (x : WittVector p (PreTilt (ultrametricClosedUnitBallSubring K) p)) : ‖fontaineThetaToField x‖ ≤ 1 :=
  ultrametricClosedUnitBallSubring_norm_le _

section Eps

variable (ε : ℕ → K) (hε0 : ε 0 = 1) (hεs : ∀ n, ε (n + 1) ^ p = ε n)
include hε0 hεs

theorem af1_eps_pow (n : ℕ) : ε n ^ p ^ n = 1 := by rw [af1_roots_pow hεs, hε0]

theorem norm_epsilon_zero_le_one : ‖ε 0‖ ≤ 1 := by rw [hε0, norm_one]

theorem af1_E_h0 (κ : ℤ_[p]) : ‖ε 0 ^ (PadicInt.toZModPow 0 κ).val‖ ≤ 1 := by
  rw [hε0, one_pow, norm_one]

theorem epsilon_pow_toZModPow_succ_pow (κ : ℤ_[p]) (n : ℕ) :
    (ε (n + 1) ^ (PadicInt.toZModPow (n + 1) κ).val) ^ p = ε n ^ (PadicInt.toZModPow n κ).val := by
  rw [← pow_mul, mul_comm, pow_mul, hεs, af1_pow_val_succ (af1_eps_pow ε hε0 hεs n)]

def af1_E (κ : ℤ_[p]) : PreTilt (ultrametricClosedUnitBallSubring K) p :=
  af1_flat (fun n => ε n ^ (PadicInt.toZModPow n κ).val) (af1_E_h0 ε hε0 hεs κ)
    (epsilon_pow_toZModPow_succ_pow ε hε0 hεs κ)

theorem af1_E_add (a b : ℤ_[p]) :
    af1_E ε hε0 hεs (a + b) = af1_E ε hε0 hεs a * af1_E ε hε0 hεs b := by
  rw [af1_E, af1_E, af1_E, ← af1_flat_mul (h0'' := by rw [hε0, one_pow, one_pow, mul_one, norm_one])
    (hrs := fun n => by rw [mul_pow, epsilon_pow_toZModPow_succ_pow ε hε0 hεs, epsilon_pow_toZModPow_succ_pow ε hε0 hεs])]
  exact af1_flat_congr _ _ _ _ fun n => af1_pow_val_add (af1_eps_pow ε hε0 hεs n) a b

theorem af1_E_one : af1_E ε hε0 hεs 1 = af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs :=
  af1_flat_congr _ _ _ _ fun n => af1_pow_val_one (af1_eps_pow ε hε0 hεs n)

theorem af1_E_zero : af1_E ε hε0 hεs 0 = 1 := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (af1_E ε hε0 hεs 0) = PreTilt.coeff n 1
  rw [af1_E, af1_flat_coeff, map_one]
  simp only [map_zero, ZMod.val_zero, pow_zero]
  rfl

theorem af1_E_nat (N : ℕ) :
    af1_E ε hε0 hεs (N : ℤ_[p]) = af1_flat ε (norm_epsilon_zero_le_one ε hε0 hεs) hεs ^ N := by
  induction N with
  | zero => rw [Nat.cast_zero, af1_E_zero, pow_zero]
  | succ N ih => rw [Nat.cast_succ, af1_E_add, ih, af1_E_one, pow_succ]

theorem af1_E_nsmul (m : ℕ) (x : ℤ_[p]) :
    af1_E ε hε0 hεs ((m : ℤ_[p]) * x) = af1_E ε hε0 hεs x ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, af1_E_zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, af1_E_add, ih, pow_succ]

theorem af1_E_untilt (κ : ℤ_[p]) : (af1_E ε hε0 hεs κ).untilt = 1 := by
  rw [af1_E, af1_flat_untilt]
  apply Subtype.ext
  simp [hε0]

end Eps

end

end AbsoluteGrothendieck.GaussFields.H1
