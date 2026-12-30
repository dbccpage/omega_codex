import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.EmbeddingRange

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]
  (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
  (D : Fin (ho_S B HH).g → CC → CC) (hD : isLogDerivations (ho_S B HH) D)
  (D' : Fin (d + 1) → Derivation ℤ HH HH)
  (hD' : ∀ k f, D' k (algebraMap (GaussCompletion K d) HH f) =
    algebraMap (GaussCompletion K d) HH (gaussCompletionPderiv K d k f))
  (k : Fin (d + 1))

def ho_e (a : HH) : CC :=
  ho_j B HH (D' k a) - (B.S0.y (Fin.cast B.hg.symm k))⁻¹ * D (extensionSettingIndex B HH k) (ho_j B HH a)

include hD in
theorem ho_e_add (a b : HH) : ho_e B HH D D' k (a + b) = ho_e B HH D D' k a + ho_e B HH D D' k b := by
  unfold ho_e
  rw [map_add, map_add, map_add, (hD _).2.1 _ (extension_embedding_mem_FF B HH a) _ (extension_embedding_mem_FF B HH b)]
  ring

include hD in
theorem ho_e_mul (a b : HH) : ho_e B HH D D' k (a * b) =
    ho_j B HH a * ho_e B HH D D' k b + ho_j B HH b * ho_e B HH D D' k a := by
  unfold ho_e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
    (hD _).2.2.1 _ (extension_embedding_mem_FF B HH a) _ (extension_embedding_mem_FF B HH b)]
  ring

include hD hD' in
theorem ho_e_alg (f : GaussCompletion K d) : ho_e B HH D D' k (algebraMap (GaussCompletion K d) HH f) = 0 := by
  unfold ho_e
  rw [hD', ho_j_alg, ho_j_alg, ho_G2 B HH D hD k f, ← mul_assoc,
    inv_mul_cancel₀ (ho_y_ne B k), one_mul, sub_self]

include hD hD' in
theorem ho_e_one : ho_e B HH D D' k 1 = 0 := by
  have h := ho_e_alg B HH D hD D' hD' k 1
  rwa [map_one] at h

include hD in
theorem ho_e_pow (a : HH) (n : ℕ) : ho_e B HH D D' k (a ^ (n + 1)) =
    ((n : CC) + 1) * ho_j B HH a ^ n * ho_e B HH D D' k a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ho_e_mul B HH D hD D' k, ih, map_pow]
    push_cast
    ring

include hD hD' in
theorem ho_e_poly (a : HH) (q : Polynomial (GaussCompletion K d)) :
    ho_e B HH D D' k (aeval a q) = ho_j B HH (aeval a (derivative q)) * ho_e B HH D D' k a := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [map_add, ho_e_add B HH D hD D' k, hq, hr, derivative_add, map_add, map_add]
    ring
  | monomial n c =>
    rw [aeval_monomial, ho_e_mul B HH D hD D' k, ho_e_alg B HH D hD D' hD' k, mul_zero, add_zero,
      derivative_monomial, aeval_monomial]
    rcases n with _ | n
    · simp [ho_e_one B HH D hD D' hD' k]
    · rw [ho_e_pow B HH D hD D' k]
      simp only [map_mul, map_pow, map_natCast, ho_j_alg, Nat.add_sub_cancel]
      push_cast
      ring

include hD hD' in
theorem extension_embedding_derivation (a : HH) : ho_j B HH (D' k a) =
    (B.S0.y (Fin.cast B.hg.symm k))⁻¹ * D (extensionSettingIndex B HH k) (ho_j B HH a) := by
  have hsep : (minpoly (GaussCompletion K d) a).Separable := by
    haveI : Algebra.IsAlgebraic (GaussCompletion K d) HH := Algebra.IsAlgebraic.of_finite _ HH
    haveI : Algebra.IsSeparable (GaussCompletion K d) HH :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact Algebra.IsSeparable.isSeparable _ a
  have h0 := ho_e_poly B HH D hD D' hD' k a (minpoly (GaussCompletion K d) a)
  rw [minpoly.aeval] at h0
  have hz : ho_e B HH D D' k 0 = 0 := by
    have h := ho_e_add B HH D hD D' k 0 0
    rw [add_zero] at h
    linear_combination -h
  rw [hz] at h0
  have hne : ho_j B HH (aeval a (derivative (minpoly (GaussCompletion K d) a))) ≠ 0 :=
    (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval _ a))
  have h1 := (mul_eq_zero.1 h0.symm).resolve_left hne
  unfold ho_e at h1
  linear_combination h1

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
