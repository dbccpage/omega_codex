import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RingOfIntegers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.SquareQuotientComplete

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]

theorem af1_roots_pow {r : ℕ → K} (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) : r n ^ p ^ n = r 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hr, ih]

theorem af1_roots_norm {r : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) :
    ‖r n‖ ≤ 1 := by
  have : ‖r n‖ ^ p ^ n ≤ 1 := by rw [← norm_pow, af1_roots_pow hr]; exact h0
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).mp this

theorem af1_pow_val_succ {x : K} {n : ℕ} (hx : x ^ p ^ n = 1) (κ : ℤ_[p]) :
    x ^ (PadicInt.toZModPow (n + 1) κ).val = x ^ (PadicInt.toZModPow n κ).val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h1 : (PadicInt.toZModPow n κ).val = (PadicInt.toZModPow (n + 1) κ).val % p ^ n := by
    rw [← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n), ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h1, ← pow_eq_pow_mod _ hx]

theorem af1_pow_val_add {x : K} {n : ℕ} (hx : x ^ p ^ n = 1) (a b : ℤ_[p]) :
    x ^ (PadicInt.toZModPow n (a + b)).val =
      x ^ (PadicInt.toZModPow n a).val * x ^ (PadicInt.toZModPow n b).val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [map_add, ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

theorem af1_pow_val_one {x : K} {n : ℕ} (hx : x ^ p ^ n = 1) :
    x ^ (PadicInt.toZModPow n (1 : ℤ_[p])).val = x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hx, pow_one]

variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

def af1_flat (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    PreTilt (ultrametricClosedUnitBallSubring K) p :=
  (⟨fun n => Ideal.Quotient.mk _ ⟨r n, af1_roots_norm h0 hr n⟩, fun n => by
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      exact hr n⟩ : Perfection (ModP (ultrametricClosedUnitBallSubring K) p) p)

theorem af1_flat_coeff (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) (n : ℕ) :
    PreTilt.coeff n (af1_flat r h0 hr) = Ideal.Quotient.mk _ ⟨r n, af1_roots_norm h0 hr n⟩ := rfl

theorem af1_flat_untilt (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    (af1_flat r h0 hr).untilt = ⟨r 0, h0⟩ := by
  show Perfection.teichmuller p (span {(p : ultrametricClosedUnitBallSubring K)}) (af1_flat r h0 hr) = _
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨⟨r n, af1_roots_norm h0 hr n⟩, rfl, ?_⟩
  have : (⟨r n, af1_roots_norm h0 hr n⟩ : ultrametricClosedUnitBallSubring K) ^ p ^ n = ⟨r 0, h0⟩ := by
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    exact af1_roots_pow hr n
  rw [this]
  exact SModEq.refl _

theorem af1_flat_congr {r s : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n)
    (h0' : ‖s 0‖ ≤ 1) (hs : ∀ n, s (n + 1) ^ p = s n) (h : ∀ n, r n = s n) :
    af1_flat r h0 hr = af1_flat s h0' hs := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (af1_flat r h0 hr) = PreTilt.coeff n (af1_flat s h0' hs)
  rw [af1_flat_coeff, af1_flat_coeff]
  congr 2
  exact h n

theorem af1_flat_mul {r s : ℕ → K} (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n)
    (h0' : ‖s 0‖ ≤ 1) (hs : ∀ n, s (n + 1) ^ p = s n) (h0'' : ‖r 0 * s 0‖ ≤ 1)
    (hrs : ∀ n, (r (n + 1) * s (n + 1)) ^ p = r n * s n) :
    af1_flat (fun n => r n * s n) h0'' hrs = af1_flat r h0 hr * af1_flat s h0' hs := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (af1_flat (fun n => r n * s n) h0'' hrs) =
    PreTilt.coeff n (af1_flat r h0 hr * af1_flat s h0' hs)
  rw [map_mul, af1_flat_coeff, af1_flat_coeff, af1_flat_coeff, ← map_mul]
  rfl

theorem tiltPthRoot_flat_eq_flat_shift (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1) (hr : ∀ n, r (n + 1) ^ p = r n) :
    tiltPthRoot p (af1_flat r h0 hr) =
      af1_flat (fun n => r (n + 1)) (af1_roots_norm h0 hr 1) (fun n => hr (n + 1)) := by
  apply Perfection.ext
  intro n
  show PreTilt.coeff n (tiltPthRoot p (af1_flat r h0 hr)) = PreTilt.coeff n (af1_flat _ _ _)
  rw [tiltPthRoot, PreTilt.coeff_frobeniusEquiv_symm]
  rfl

def unitBallMapOfIsometry (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) : ultrametricClosedUnitBallSubring K →+* ultrametricClosedUnitBallSubring K :=
  ((σ : K →+* K).comp (ultrametricClosedUnitBallSubring K).subtype).codRestrict (ultrametricClosedUnitBallSubring K) fun x => by
    show ‖σ (x : K)‖ ≤ 1
    rw [hσ]; exact x.2

theorem coe_unitBallMapOfIsometry_apply (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (x : ultrametricClosedUnitBallSubring K) :
    ((unitBallMapOfIsometry σ hσ x : ultrametricClosedUnitBallSubring K) : K) = σ x := rfl

theorem af1_tiltMap_flat (σ : K ≃+* K) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (r : ℕ → K) (h0 : ‖r 0‖ ≤ 1)
    (hr : ∀ n, r (n + 1) ^ p = r n) :
    af1_tiltMap p (unitBallMapOfIsometry σ hσ) (af1_flat r h0 hr) =
      af1_flat (fun n => σ (r n)) (by rw [hσ]; exact h0) (fun n => by rw [← map_pow, hr]) := by
  apply Perfection.ext
  intro n
  rfl

end

end AbsoluteGrothendieck.GaussFields.H1
