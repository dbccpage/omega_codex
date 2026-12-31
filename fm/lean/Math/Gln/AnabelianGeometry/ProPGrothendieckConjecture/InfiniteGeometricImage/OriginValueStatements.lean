import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable {k : Type} [Field k] {h r : ℕ} (P : GeneratorValueData k h) (β : k) (n : ℕ)
def e0 (A : Type) [CommRing A] : PolynomialPowerSeries A →+* A := Polynomial.constantCoeff.comp constantCoeff
def Up {I A : Type} [Zero A] (μ : I → k) (m : k) (x : I → A) : Prop := ∀ a, x a ≠ 0 → ∃ i : ℕ, μ a = m + i
def GeneratorValueData.IsGradedCohomologyBasis (μ : Fin r → k) (p : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries k⟦X⟧)) (q : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)) (B : Matrix (Fin r) (Fin r) (PolynomialPowerSeries k⟦X⟧)) : Prop := r ≤ 2 * h ∧ q * p = 1 ∧ q *ᵥ P.ξ = 0 ∧
  (∀ z, mu P.ξ z = 0 → ∃ f : PolynomialPowerSeries k⟦X⟧, z = p *ᵥ (q *ᵥ z) + f • P.ξ) ∧ IsMatrixOfWeight β 1 μ μ B ∧ ∀ b, mu P.ξ (p · b) = 0 ∧ q *ᵥ P.th β (p · b) = Pi.single b (algebraMap k _ (μ b)) ∧ ∀ a, X ^ n ∣ (q *ᵥ P.de β (p · b)) a - B a b
end
def StrictAtGoodPoint : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) h r (Q : GeneratorValueData k h) n (μ : Fin r → k) p q B M, Q.IsCocycleOperatorPair 0 (n + 1) → Q.IsGoodGeneratorPoint → Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B → M = B.map (j ∘ e0 _) →
  ∀ x, (Up μ 1 x → M *ᵥ x = 0) ∧ Up μ (-1) (M *ᵥ x) ∧ (Up μ 1 (M *ᵥ x) → ∃ y, Up μ 0 y ∧ M *ᵥ x = M *ᵥ y)
def SecondPlaneAtGoodPoint : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) h r (Q Q' : GeneratorValueData k h) n (μ : Fin r → k) p q B f, Q.IsCocycleOperatorPair 0 (n + 1) → Q.IsGoodGeneratorPoint → Q.IsGradedCohomologyBasis 0 (n + 1) μ p q B → Q'.IsCocycleOperatorPair 1 2 →
  Q.AgreeAfterMaps Q' constantCoeff constantCoeff → f = (PowerSeries.map Polynomial.constantCoeff).comp (mp j.toRingHom) → ∀ z : _ → Ω⟦X⟧, X ^ 2 ∣ mu (f ∘ Q'.ξ) z → Up μ 1 (q.map (j ∘ e0 _) *ᵥ (constantCoeff ∘ z)) →
    ∃ (c : Ω⟦X⟧) (y : Fin r → Ω), Up μ (-1) y ∧ ∀ i, X ^ 2 ∣ (Q'.B.map f *ᵥ z) i - c * f (Q'.ξ i) - X * C ((p.map (j ∘ e0 _) *ᵥ y) i)
def OfV : Prop := StrictAtGoodPoint ∧ (GradedCohomologyBasis → StrictAtGoodPoint → SecondPlaneAtGoodPoint)
end ProPGrothendieck.SO.F
