import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part01.StatementsPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part01.StatementsPart01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.E
open Module Polynomial TensorProduct Filter
section
variable {M I : Type} [AddCommGroup M] [Module ℚ M] [Fintype I] (p a : ℕ) (q : LinearMap.BilinForm ℚ M) (o : Fin 3 → End ℚ M) (e θ : I → End ℚ M)
def IsQuaternionOrthogonalLines : Prop := q.IsSymm ∧ (∀ x ≠ 0, 0 < q x x) ∧ o 0 * o 1 = -(o 1 * o 0) ∧ aeval (o 2) (cyclotomic p ℤ) = 0 ∧ (∀ x y, q (o 2 x) (o 2 y) = q x y) ∧ (∀ s ≠ 2, IsUnit (o s) ∧ Commute (o s) (o 2) ∧ (∀ x y, q (o s x) y = -q x (o s y)) ∧ ∀ i, Commute (o s) (θ i)) ∧ ∑ i, e i = 1 ∧
  ∀ i, finrank ℚ (e i).range = 2 * (p - 1) ∧ (∀ s, Commute (o s) (e i)) ∧ Commute (θ i) (e i) ∧ θ i * o 2 = o 2 ^ a * θ i ∧ (∀ x y, q (θ i x) (θ i y) = q x y) ∧ ∀ j ≠ i, ∀ x y, q (e i x) (e j y) = 0
def IsLineMapWithMultiplier (i j : I) (υ : ℚ) : Prop := ∃ f : End ℚ M, e j * f * e i = f ∧ (∀ s, Commute (o s) f) ∧ f * θ i = θ j * f ∧ ∀ x y, q (f x) (f y) = υ * q (e i x) (e i y)
end
def LevelwiseRationalMultiple : Prop := ∀ (p a : ℕ) [Fact p.Prime] (M M' I : Type) [AddCommGroup M] [Module ℚ M] [AddCommGroup M'] [Module ℚ M'] [Fintype I] q o (e θ : I → End ℚ M) q' o' (e' θ' : I → End ℚ M') (φ : ℚ_[p] ⊗[ℚ] M' →ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] M) (ψ : ℚ_[p] ⊗[ℚ] M →ₗ[ℚ_[p]] ℚ_[p] ⊗[ℚ] M'),
  orderOf (a : ZMod p) = p - 1 → IsQuaternionOrthogonalLines p a q o e θ → IsQuaternionOrthogonalLines p a q' o' e' θ' → Function.Injective φ → (∀ s, φ ∘ₗ (o' s).baseChange _ = (o s).baseChange _ ∘ₗ φ) → (∀ i, φ ∘ₗ (e' i).baseChange _ = (e i).baseChange _ ∘ₗ φ ∧ φ ∘ₗ (θ' i).baseChange _ = (θ i).baseChange _ ∘ₗ φ) →
  (∀ x y, q'.baseChange ℚ_[p] (ψ x) y = q.baseChange ℚ_[p] x (φ y)) → (∀ i j, IsLineMapWithMultiplier q o e θ i j 1 ∧ ∀ υ > 0, IsLineMapWithMultiplier q' o' e' θ' i j υ → ∀ l, l.Prime → l ≠ p → Even (padicValRat l υ)) →
  ∃ (n : ℕ) (P : Fin n → ℚ_[p][X]) (c : Fin n → ℚ_[p]) (w : Fin n → M' →ₗ[ℚ] M), ∑ k, P k = 1 ∧ ∀ k, aeval (φ ∘ₗ ψ : End _ _) (P k) ∘ₗ φ = c k • (w k).baseChange _
section
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.T.L ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.P
open AbsoluteGrothendieck.L0 (Qb)
def TailWithReductionAction : Prop := CurveTowers.T.L.AW fun p _ _ T v D ζ O => ∀ W s (l : O →* Multiplicative ℤ_[p]) z, Continuous l → Function.Surjective l → IsLocalSimpleZero T v D ζ W s l z → ∀ᶠ m in atTop, ∀ y y₁ y₂ (L : ℕ → IntermediateField (Qb p) T.KK), ∀ d ∈ P.CharacterLevelSubgroup₃ l (m + 1),
  (∀ k, L k = fx _ T.af (P.CharacterLevelSubgroup₃ l k)) → Km T ζ l (m + 2) y₁ → y ≠ 0 → y₂ ≠ 0 → y₂ ^ p ∈ L m → y / (y₁ * y₂) ∈ L (m + 1) → T.af d y = ζ 1 • y → ∃ r ∈ (Qb p)⟮s⟯, ∃ w ∈ (Qb p)⟮s, y⟯, ∃ U, IsArtinSchreierTail p (L (m + 1))⟮y⟯ (T.af d) r w U ∧
    ∀ (τ : RingAut T.KK) (a : ℕ), τ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W → MovesLocalPointTo T W τ z z → LocalAutomorphismCondition T v τ → (∀ x, v (τ x) = v x ∧ ∀ k, τ x ∈ L k ↔ x ∈ L k) → ¬ p ∣ a → τ y / y ^ a ∈ L (m + 1) → τ y₁ / y₁ ^ a ∈ L 0 → τ (algebraMap _ _ (ζ 1)) = algebraMap _ _ (ζ 1) →
      ∃ e ∈ P.CharacterLevelSubgroup₃ l m, (a = 1 → e ∈ P.CharacterLevelSubgroup₃ l (m + 1)) ∧ ∀ σ, σ = τ * T.af e → (∀ x, σ x ∈ U ↔ x ∈ U) ∧ ∃ (α : Qb p) (j : ℕ), ‖α ^ 2 - a‖ < 1 ∧ U.valuation (σ r - α • r) < 1 ∧ U.valuation (σ w - a * w - j) < 1
end
def OfV : Prop := ThirdPartFirstStatement → LevelwiseRationalMultiple
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.E
