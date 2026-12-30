import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
noncomputable section

theorem gaussCompletion_induction (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) (Z : Set (GaussCompletion K d))
    (hcl : IsClosed Z) (hκ : ∀ c, gaussCompletionConst K d c ∈ Z) (hθ : ∀ l, gaussCompletionVar K d l ∈ Z)
    (hadd : ∀ a ∈ Z, ∀ b ∈ Z, a + b ∈ Z) (hmul : ∀ a ∈ Z, ∀ b ∈ Z, a * b ∈ Z) (hinv : ∀ a ∈ Z, a⁻¹ ∈ Z)
    (f : GaussCompletion K d) : f ∈ Z := by
  have hP : ∀ P : MvPolynomial (Fin (d + 1)) K, toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) P) ∈ Z := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      have h := hκ a
      rw [gaussCompletionConst, RingHom.comp_apply, algebraMap_eq_C_div_one, map_one, div_one] at h
      exact h
    | add P Q hP hQ => rw [RingHom.map_add, RingHom.map_add]; exact hadd _ hP _ hQ
    | mul_X P n hP => rw [map_mul, map_mul]; exact hmul _ hP _ (hθ n)
  refine DenseRange.induction_on (p := fun f => f ∈ Z) denseRange_ι f hcl fun g => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (d + 1)) K) g
  rw [map_div₀, div_eq_mul_inv]
  exact hmul _ (hP a) _ (hinv _ (hP b))

theorem derivation_eq_zero_of_separable {F HH CC : Type} [Field F] [Field HH] [Field CC] [Algebra F HH] [Algebra.IsSeparable F HH]
    (j : HH →+* CC) (δ : HH → CC) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = j a * δ b + j b * δ a) (h0 : ∀ f : F, δ (algebraMap F HH f) = 0) (a : HH) :
    δ a = 0 := by
  have hq : ∀ q : Polynomial F, δ (Polynomial.aeval a q) = j (Polynomial.aeval a q.derivative) * δ a := by
    intro q
    induction q using Polynomial.induction_on with
    | C c => simp [h0]
    | add q r hq hr => simp only [map_add, hadd, hq, hr]; ring
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, hmul, ih, Polynomial.derivative_mul (g := Polynomial.X)]
      simp only [Polynomial.aeval_X, Polynomial.derivative_X, mul_one, map_add, map_mul]
      ring
  have h1 := hq (minpoly F a)
  have hz : δ 0 = 0 := by simpa using h0 0
  rw [minpoly.aeval, hz] at h1
  have h2 : Polynomial.aeval a (minpoly F a).derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F a).aeval_derivative_ne_zero (minpoly.aeval F a)
  exact (mul_eq_zero.1 h1.symm).resolve_left ((map_ne_zero j).2 h2)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
