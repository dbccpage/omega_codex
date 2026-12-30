import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.BoundednessTempered
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.CharacterBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.SummableOffBadPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.StripBounds.ExponentialSum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.StripExponentialBound
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGaloisProofs.TowerRankinSelbergBounds ArtinGaloisProofs.e_adj

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ser_bd' (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (a : Dat k) (t : Tw.Dat) {N : ℕ} {Cb ϑ : ℝ}
    (hCb : 0 ≤ Cb) (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (hN : ∀ w, (t w).card = N)
    (ha : ∀ w m, 0 < m → ‖a w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * (m : ℝ))) (u : ℂ) (hu : 1 ≤ u.re)
    (p : PS Tw) : ‖ser Tw Sig a t u p‖ ≤ N * Cb * RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) := by
  have hq := qpos p.1.1
  have hq1 := one_lt_residueCard₁₈ p.1.1
  unfold ser
  split_ifs
  · simp only [norm_zero]; positivity
  rw [norm_div, norm_mul, den_norm, div_le_iff₀ (by positivity)]
  have h1 : ‖ps (t p.1) (p.2 + 1)‖ ≤ N := (ps_le (ht p.1) _).trans (by rw [hN])
  have h2 := ha p.1.1 (p.2 + 1) (Nat.succ_pos _)
  have hp : (1 : ℝ) ≤ p.2 + 1 := by linarith [(p.2.cast_nonneg : (0 : ℝ) ≤ p.2)]
  have e : RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re)) =
      RamanujanSelberg.q p.1.1 ^ ((1 / 2 - ϑ) * ((p.2 + 1 : ℕ) : ℝ)) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (u.re - 1)) := by
    rw [← Real.rpow_add hq, ← Real.rpow_add hq]; congr 1; push_cast; ring
  have h3 : 1 ≤ RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (u.re - 1)) :=
    Real.one_le_rpow hq1.le (mul_nonneg (by linarith) (by linarith))
  calc ‖ps (t p.1) (p.2 + 1)‖ * ‖a p.1.1 (p.2 + 1)‖
      ≤ N * (Cb * RamanujanSelberg.q p.1.1 ^ ((1 / 2 - ϑ) * ((p.2 + 1 : ℕ) : ℝ))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ N * (Cb * RamanujanSelberg.q p.1.1 ^ ((1 / 2 - ϑ) * ((p.2 + 1 : ℕ) : ℝ))) *
          RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (u.re - 1)) * (p.2 + 1) := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h3 hp)
    _ = N * Cb * RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) *
        ((p.2 + 1) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) := by
        rw [show N * Cb * RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) *
          ((p.2 + 1) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) = N * Cb * (p.2 + 1) *
          (RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) * RamanujanSelberg.q p.1.1 ^ ((p.2 + 1) * (1 / 2 + u.re))) by ring, e]
        ring

theorem twistedPartialEulerProduct_bd (Tw : Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (a : Dat k) (N : ℕ) {Cb ϑ : ℝ} (hϑ : 0 < ϑ)
    (hCb : 0 ≤ Cb) (ha : ∀ w m, 0 < m → ‖a w m‖ ≤ Cb * RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * (m : ℝ))) :
    ∃ A : ℝ, ∀ t : Tw.Dat, (∀ w, ∀ z ∈ t w, ‖z‖ = 1) → (∀ w, (t w).card = N) →
      ∀ u : ℂ, 1 ≤ u.re → ‖TwistedPartialEulerProduct Tw Sig a t u‖ ≤ A := by
  have hs : Summable fun p : PS Tw => RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1))) := summable_residue_card_pow_off_bad_places Tw (by linarith)
  refine ⟨Real.exp (∑' p : PS Tw, N * Cb * RamanujanSelberg.q p.1.1 ^ (-((1 + ϑ) * (p.2 + 1)))), fun t ht hN u hu => ?_⟩
  rw [twistedPartialEulerProduct_eq]
  exact norm_exp_tsum_le (hs.mul_left _) (ser_bd' Tw Sig a t hCb ht hN ha u hu)

end ArtinGaloisProofs.StripExponentialBound
