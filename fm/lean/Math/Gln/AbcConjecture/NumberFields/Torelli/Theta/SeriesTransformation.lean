import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

variable {g : ℕ}

private lemma dotProduct_mulVec_comm_of_isSymm {Ω : ComplexSquareMatrix₈ g} (hΩ : Ω.IsSymm) (u v : Fin g → ℂ) :
    u ⬝ᵥ Ω *ᵥ v = v ⬝ᵥ Ω *ᵥ u := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΩ.eq]

private lemma eq_tsum (Ω : ComplexSquareMatrix₈ g) (a b z : Fin g → ℂ) :
    thetaWithCharacteristic Ω a b z = ∑' n : Fin g → ℤ,
      exp (π * I * (((fun j => (n j : ℂ)) + a) ⬝ᵥ Ω *ᵥ ((fun j => (n j : ℂ)) + a)) +
        2 * π * I * (((fun j => (n j : ℂ)) + a) ⬝ᵥ (z + b))) := rfl

private lemma zero_eq_tsum (Ω : ComplexSquareMatrix₈ g) (z : Fin g → ℂ) :
    thetaWithCharacteristic Ω 0 0 z = ∑' n : Fin g → ℤ,
      exp (π * I * ((fun j => (n j : ℂ)) ⬝ᵥ Ω *ᵥ fun j => (n j : ℂ)) +
        2 * π * I * ((fun j => (n j : ℂ)) ⬝ᵥ z)) := by
  simp only [eq_tsum, add_zero]

private lemma zero_add_intCast (Ω : ComplexSquareMatrix₈ g) (z : Fin g → ℂ) (q : Fin g → ℤ) :
    thetaWithCharacteristic Ω 0 0 (z + fun j => (q j : ℂ)) = thetaWithCharacteristic Ω 0 0 z := by
  rw [zero_eq_tsum, zero_eq_tsum]
  congr 1
  funext n
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, n j * q j, ?_⟩
  have h : (fun j => (n j : ℂ)) ⬝ᵥ (fun j => (q j : ℂ)) = ((∑ j, n j * q j : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [dotProduct_add, h]
  ring

private lemma zero_add_mulVec_intCast {Ω : ComplexSquareMatrix₈ g} (hΩ : Ω.IsSymm) (z : Fin g → ℂ)
    (p : Fin g → ℤ) :
    thetaWithCharacteristic Ω 0 0 (z + Ω *ᵥ fun j => (p j : ℂ)) =
      exp (-(π * I * ((fun j => (p j : ℂ)) ⬝ᵥ Ω *ᵥ fun j => (p j : ℂ)) +
        2 * π * I * ((fun j => (p j : ℂ)) ⬝ᵥ z))) * thetaWithCharacteristic Ω 0 0 z := by
  rw [zero_eq_tsum, zero_eq_tsum, ← tsum_mul_left, ← (Equiv.subRight p).tsum_eq]
  congr 1
  funext m
  rw [← exp_add]
  congr 1
  have hc : (fun j => ((Equiv.subRight p m j : ℤ) : ℂ)) =
      (fun j => (m j : ℂ)) - fun j => (p j : ℂ) := by
    funext j
    simp
  rw [hc]
  simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, dotProduct_add]
  rw [dotProduct_mulVec_comm_of_isSymm hΩ (fun j => (p j : ℂ)) (fun j => (m j : ℂ))]
  ring

private lemma thetaChar_eq_exp_mul_thetaChar_zero {Ω : ComplexSquareMatrix₈ g} (hΩ : Ω.IsSymm) (e d w : Fin g → ℂ) :
    thetaWithCharacteristic Ω e d w = exp (π * I * (e ⬝ᵥ Ω *ᵥ e) + 2 * π * I * (e ⬝ᵥ (w + d))) *
      thetaWithCharacteristic Ω 0 0 (w + d + Ω *ᵥ e) := by
  rw [eq_tsum, zero_eq_tsum, ← tsum_mul_left]
  congr 1
  funext n
  rw [← exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, mulVec_add]
  rw [dotProduct_mulVec_comm_of_isSymm hΩ e (fun j => (n j : ℂ))]
  ring

private lemma symplectic_eq_dotProduct (x y : Euc g) :
    (sy x y : ℂ) = (fun j => ((x j).re : ℂ)) ⬝ᵥ (fun j => ((y j).im : ℂ)) -
      (fun j => ((x j).im : ℂ)) ⬝ᵥ (fun j => ((y j).re : ℂ)) := by
  rw [sy, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Complex.im_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]
  ring

theorem Theta.seriesLaws_proof [UptoEnergy] : GaussLaws → SeriesLaws := by
  intro hG g
  have hsum : ∀ a b c d : Fin g → ℂ, a + b + (c + d) = a + c + b + d := fun a b c d => by abel
  refine ⟨fun x => exp (((π * ∑ j, (x j).re * (x j).im : ℝ) : ℂ) * I), ?_,
    fun Ω hΩ => ⟨?_, ?_, ?_⟩⟩
  · intro l hl
    obtain ⟨p, q, hpq⟩ := ((hG g).2 l).1 hl
    have h : ((π * ∑ j, ((2 • l) j).re * ((2 • l) j).im : ℝ) : ℂ) * I =
        ((∑ j, 2 * (q j * p j) : ℤ) : ℂ) * (2 * π * I) := by
      simp only [hpq, two_nsmul, PiLp.add_apply, add_re, add_im, intCast_re, intCast_im, mul_re,
        mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h, exp_int_mul_two_pi_mul_I]
  · intro l hl
    obtain ⟨p, q, hpq⟩ := ((hG g).2 l).1 hl
    refine ⟨norm_exp_ofReal_mul_I _, fun x => ?_⟩
    have hre : (fun j => (((x + l) j).re : ℂ)) =
        (fun j => ((x j).re : ℂ)) + fun j => (q j : ℂ) := by
      funext j
      simp [hpq]
    have him : (fun j => (((x + l) j).im : ℂ)) =
        (fun j => ((x j).im : ℂ)) + fun j => (p j : ℂ) := by
      funext j
      simp [hpq]
    have hlre : (fun j => ((l j).re : ℂ)) = fun j => (q j : ℂ) := by
      funext j
      simp [hpq]
    have hlim : (fun j => ((l j).im : ℂ)) = fun j => (p j : ℂ) := by
      funext j
      simp [hpq]
    have hχ : ((π * ∑ j, (l j).re * (l j).im : ℝ) : ℂ) * I =
        π * I * ((fun j => (q j : ℂ)) ⬝ᵥ fun j => (p j : ℂ)) := by
      simp [hpq, dotProduct, Finset.mul_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [thetaUnitaryGauge, per]
    rw [hre, him, mulVec_add, hsum, zero_add_intCast, zero_add_mulVec_intCast hΩ.1, hχ,
      symplectic_eq_dotProduct, hlre, hlim]
    rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add, ← exp_add]
    congr 2
    generalize (fun j => ((x j).re : ℂ)) = A
    generalize (fun j => ((x j).im : ℂ)) = B
    generalize (fun j => (p j : ℂ)) = P
    generalize (fun j => (q j : ℂ)) = Q
    simp only [add_dotProduct, dotProduct_add, Nat.cast_one, mul_one]
    rw [dotProduct_mulVec_comm_of_isSymm hΩ.1 P B, dotProduct_comm Q B, dotProduct_comm Q P]
    ring
  · intro z
    rw [zero_eq_tsum, zero_eq_tsum, ← (Equiv.neg (Fin g → ℤ)).tsum_eq]
    congr 1
    funext n
    have hn : (fun j => (((Equiv.neg (Fin g → ℤ)) n j : ℤ) : ℂ)) = -fun j => (n j : ℂ) := by
      funext j
      simp
    rw [hn, neg_dotProduct, neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg, dotProduct_neg,
      neg_neg]
  · intro δ x
    have him : (fun j => (((2 • x + δ) j).im : ℂ)) =
        (2 : ℂ) • (fun j => ((x j).im : ℂ)) + fun j => ((δ j).im : ℂ) := by
      funext j
      simp [two_nsmul]
      ring
    have hre : (fun j => (((2 • x + δ) j).re : ℂ)) =
        (2 : ℂ) • (fun j => ((x j).re : ℂ)) + fun j => ((δ j).re : ℂ) := by
      funext j
      simp [two_nsmul]
      ring
    have hdot : ∑ j, ((δ j).im : ℂ) * ((δ j).re : ℂ) =
        (fun j => ((δ j).im : ℂ)) ⬝ᵥ fun j => ((δ j).re : ℂ) := rfl
    rw [thetaChar_eq_exp_mul_thetaChar_zero hΩ.1]
    simp only [thetaUnitaryGauge, per]
    rw [him, hre, show ∀ (A B D E : Fin g → ℂ), (2 : ℂ) • (Ω *ᵥ B + A) + D + Ω *ᵥ E =
      Ω *ᵥ ((2 : ℂ) • B + E) + ((2 : ℂ) • A + D) from fun A B D E => by
        rw [mulVec_add, mulVec_smul, smul_add]; abel]
    push_cast
    rw [hdot, symplectic_eq_dotProduct, ← mul_assoc, ← exp_add, ← mul_assoc (exp _), ← exp_add]
    congr 2
    generalize (fun j => ((x j).re : ℂ)) = A
    generalize (fun j => ((x j).im : ℂ)) = B
    generalize (fun j => ((δ j).re : ℂ)) = D
    generalize (fun j => ((δ j).im : ℂ)) = E
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, mulVec_add,
      mulVec_smul, smul_eq_mul]
    rw [dotProduct_mulVec_comm_of_isSymm hΩ.1 E B, dotProduct_comm A E]
    ring

end AbcNumberFields.Torelli
