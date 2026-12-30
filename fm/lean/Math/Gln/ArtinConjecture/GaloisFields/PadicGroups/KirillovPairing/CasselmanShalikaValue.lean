import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.WeightExponents
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormSum
variable {m : ℕ}

def CasselmanShalikaValue {m : ℕ} (q : ℕ) (α : Fin (m + 1) → ℂ) (l : Fin (m + 1) → ℤ) : ℂ :=
  if Antitone l then (Real.sqrt q : ℂ) ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * l i)) *
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight l α else 0

theorem sq_sqrt_zpow (q : ℝ) (hq : 0 ≤ q) (n : ℤ) : (Real.sqrt q ^ n) ^ 2 = q ^ n := by
  rw [← zpow_natCast (Real.sqrt q ^ n) 2, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, Real.sq_sqrt hq]

theorem term (q : ℕ) (hq : 1 < q) (α : Fin (m + 1) → ℂ) (hα : ∀ i, ‖α i‖ = 1) (e : Fin (m + 1) → ℤ)
    (b : {b : Fin m → ℕ // Antitone b}) :
    (∏ i : Fin m, (q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i)) *
      (CasselmanShalikaValue q α (ExtendByZeroExponent (torusIndexOfPartition e b) - e) * conj (CasselmanShalikaValue q α (ExtendByZeroExponent (torusIndexOfPartition e b) - e))) =
      (((q : ℝ) ^ kap e : ℝ) : ℂ) * (((q : ℝ) ^ (-(∑ i, (b.1 i : ℝ))) *
        ‖ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α‖ ^ 2 : ℝ) : ℂ) := by
  have hq0 : (q : ℝ) ≠ 0 := by have : (1 : ℝ) < q := by exact_mod_cast hq
                               positivity
  have hy : ∏ i, α i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    intro h; have := hα i; rw [h, norm_zero] at this; exact zero_ne_one this
  have hn : ‖∏ i, α i‖ = 1 := by rw [norm_prod]; exact Finset.prod_eq_one fun i _ => hα i
  have hA : Antitone (fun j => ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1 j + -e (Fin.last m)) := fun i j h => by
    simpa using extendZero_antitone b.2 h
  rw [lam_g, CasselmanShalikaValue, if_pos hA, RCLike.mul_conj, norm_mul, schurIntWeight_add _ _ _ hy, norm_mul, norm_zpow, norm_zpow, hn, _root_.one_zpow,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hP : (∏ i : Fin m, (q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i)) =
      (((q : ℝ) ^ (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i) : ℝ) : ℂ) := by
    rw [prod_zpow_eq _ (by exact_mod_cast hq0)]; push_cast; rfl
  have key : ((q : ℝ) ^ (∑ i : Fin m, ((m : ℤ) - 1 - 2 * i.val) * torusIndexOfPartition e b i)) *
      (Real.sqrt q ^ (-(∑ i : Fin (m + 1), ((m : ℤ) - 2 * (i : ℤ)) * (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1 i + -e (Fin.last m)))) *
        ‖ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α‖) ^ 2 =
      (q : ℝ) ^ kap e * ((q : ℝ) ^ (-(∑ i, (b.1 i : ℝ))) * ‖ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b.1) α‖ ^ 2) := by
    rw [mul_pow, sq_sqrt_zpow _ (Nat.cast_nonneg _), ← mul_assoc, ← zpow_add₀ hq0,
      show (-(∑ i, (b.1 i : ℝ))) = (((-(∑ i, (b.1 i : ℤ))) : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      ← mul_assoc, ← zpow_add₀ hq0]
    congr 2
    exact expo e b.1
  rw [hP]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) key
  simpa using h2

theorem vol_pos {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (hK : ArtinGalois.EllipticWhittakerLocal.IsCompactMeasureNormalized D) (hq : 1 < x.q) (m : ℕ) :
    0 < (D.dk m Set.univ).toReal := by
  have h1 : 0 < (D.dx {a | ‖a‖ ≤ 1}).toReal := by
    have hs := D.self
    apply ENNReal.toReal_pos
    · intro h; rw [h, zero_mul] at hs; exact zero_ne_one hs
    · intro h
      rw [h] at hs
      by_cases h2 : D.dx {b | ∀ a, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} = 0
      · rw [h2, mul_zero] at hs; exact zero_ne_one hs
      · rw [ENNReal.top_mul h2] at hs; exact ENNReal.top_ne_one hs
  have hq' : (1 : ℝ) < x.q := by exact_mod_cast hq
  have h2 : 0 < ∏ i ∈ Finset.range m, (1 - (x.q : ℝ) ^ (-((i : ℤ) + 1))) := Finset.prod_pos fun i _ => by
    have : (x.q : ℝ) ^ (-((i : ℤ) + 1)) < 1 := by
      rw [show -((i : ℤ) + 1) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq' (Nat.succ_ne_zero i))
    linarith
  have h3 := mul_pos (pow_pos h1 (m * (m + 1) / 2)) h2
  rw [hK m, ENNReal.toReal_ofReal h3.le]
  exact h3

end ArtinGaloisProofs.KirillovFormSum
