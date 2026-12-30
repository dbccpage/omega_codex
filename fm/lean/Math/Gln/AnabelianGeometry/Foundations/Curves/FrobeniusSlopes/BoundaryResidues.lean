import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Newton
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.DivisorFunction

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

section
variable {O k R E W Z : Type} [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] (Λ : LineExpansionData O k R E) (c : Cu O k R E W Z)
def rs (T : Finset Z) (v : W) : O := ∑ b ∈ c.β, Λ.co (-1) (Λ.lb (some b) (Algebra.trace R W v)) - Λ.co 1 (Λ.lb none (Algebra.trace R W v)) + ∑ z ∈ T, Λ.co (-1) (c.l z v)
def HasLargeBoundaryOrder (T : Finset Z) (C : ℕ) (x : W) : Prop := (∀ b : Option k, (∀ a ∈ b, a ∈ c.β) → ∀ i, ∀ n ≤ (C : ℤ), Λ.π ∣ Λ.co n (Λ.lb b (c.pb.basis.repr x i))) ∧ ∀ z ∈ T, ∀ n ≤ 0, Λ.π ∣ Λ.co n (c.l z x)
end
def BoundaryResidueStatement : Prop := ForallLineCoverData fun O _ _ _ _ Z _ _ _ _ _ _ _ _ _ Λ c => ∀ s si h (o : Z →₀ ℕ) (T : Finset Z) (a i j J : ℕ), s * si = 1 → (∃ e d, Cu.HasPoleBoundsOnCover Λ c c.β e d s) → (∃ β e d, Cu.HasPoleBoundsOnCover Λ c β e d si ∧ Cu.HasPoleBoundsOnCover Λ c β e d h) →
  (∀ z, o z ≤ a ∧ ¬ Λ.π ∣ Λ.co (o z) (c.l z s) ∧ ∀ n < (o z : ℤ), Λ.π ∣ Λ.co n (c.l z s)) → (∀ z ∉ T, Λ.HasPoleBoundModPower 0 0 (c.l (c.fr^[J] z) h)) → (Λ.p : O) ^ j ∣ Λ.π ^ i → Λ.p ^ j * (a * i + 1) ≤ (Λ.p ^ Λ.f) ^ J →
  (Λ.p : O) ^ j ∣ ∑ z ∈ o.support \ T, o z * Λ.co 0 (c.l (c.fr^[J] z) h) + rs Λ c T (c.F^[J] h * c.δ s * si)
def CoverInverseBound : Prop := ForallLineCoverData fun O _ _ _ _ Z _ _ _ _ _ _ _ _ _ Λ c => ∃ C, ∀ s si σ v β (T : Finset Z) (a e d i j N : ℕ), s * si = 1 → Cu.HasPoleBoundsOnCover Λ c β a a σ → Cu.HasPoleBoundsOnCover Λ c β a a (s * σ - 1) → HasLargeBoundaryOrder Λ c T C (s * σ - 1) → Cu.HasPoleBoundsOnCover Λ c β e d v →
  (Λ.p : O) ^ j ∣ Λ.π ^ i → Λ.p ^ j * (d + e * i + C * (a + 1) * (i + 1)) ≤ Λ.p ^ N → (Λ.p : O) ^ j ∣ rs Λ c T (v * si) - rs Λ c T (v * σ ^ Λ.p ^ N * s ^ (Λ.p ^ N - 1))
def ForAllMultiplicativeLifts (P : ∀ (_ _ : ℕ) (O k ka : Type) [CommRing O] [Field k] [Field ka] [Algebra ka k] (_ : O) (_ : k →*₀ O), Prop) : Prop := ∀ (p w : ℕ) (O k ka : Type) [CommRing O] [IsDomain O] [CharZero O]
  [IsDiscreteValuationRing O] [Field k] [IsAlgClosed k] [Field ka] [Finite ka] [Algebra ka k] (π ζ : O) [IsAdicComplete (Ideal.span {π}) O] (r : O →+* k) (τ : k →*₀ O), p.Prime → Irreducible π →
  1 ≤ w → Associated (p : O) (π ^ w) → IsPrimitiveRoot ζ p → r π = 0 → (∀ a, r (τ a) = a) → P p w O k ka π τ
def TeichmullerPowerDigitSumBound : Prop := ForAllMultiplicativeLifts fun p w _ k ka _ _ _ _ π τ => ∀ m c : ℕ, w * (p.digits m).sum ≤ (p - 1) * c → FunctionFieldLFunctionRoots₂.IsIntegralCharacterCombination π c fun a : ka => τ (algebraMap ka k a) ^ m
def TeichmullerFiniteGroupBound : Prop := ForAllMultiplicativeLifts fun p w O k ka _ _ _ _ π τ => ∀ (W Q : Type) [CommRing W] [Algebra O W] [AddCommGroup Q] [Finite Q] (n N c : ℕ) (e e' : Fin n → W) (cl : (Fin n → ka) →+ Q) (lam : Q → (W →ₗ[O] O)),
  (Nat.card Q : O) ∣ π ^ c → FunctionFieldLFunctionRoots₂.IsIntegralCharacterCombination π (w * (N + 1) + c) fun a => lam (cl a) ((∑ i, τ (algebraMap ka k (a i)) • e' i) * (∑ i, τ (algebraMap ka k (a i)) • e i) ^ (p ^ N - 1))
def TeichmullerAdditiveMapBound : Prop := ForAllMultiplicativeLifts fun _ w _ k ka _ _ _ _ π τ => ∀ (n : ℕ) (g : (Fin n → ka) →+ k), FunctionFieldLFunctionRoots₂.IsIntegralCharacterCombination π w fun a => τ (g a)
def M1 : Prop := FunctionFieldLFunctionRoots₂.ForAllGeometricCurves fun ka K k L _ _ _ _ _ _ _ _ c _ _ => ∀ S : Finset (PadicSections.B.HPlace ka K), ∃ (S' : Finset (PadicSections.B.HPlace ka K)) (t u : K) (f : ka[X][X]) (g : ka[X]), S ⊆ S' ∧ Transcendental ka t ∧ g ≠ 0 ∧ f.Monic ∧
  Irreducible (f.map (mapRingHom (algebraMap ka k))) ∧ (f.map (aeval t).toRingHom).IsRoot u ∧ IntermediateField.adjoin ka {t, u} = ⊤ ∧ (∀ b : k, aeval b g ≠ 0 → (f.map (aeval b).toRingHom).Separable) ∧
  ∀ x, c.bl x ∉ S' ↔ algebraMap K L t ∈ x.1 ∧ aeval (FunctionFieldLFunctionRoots₂.vl x (algebraMap K L t)) g ≠ 0
def ModelExistenceOfHypotheses : Prop := FunctionFieldLFunctionRoots₂.CzU → LnE → LinePartialFractionsResidues → LineFrobeniusSplitting → CuE → C1 → C2 → MoE → GmX → BoundaryResidueStatement → CoverInverseBound → TeichmullerFiniteGroupBound → TeichmullerAdditiveMapBound → M1 → MdX

end FrobeniusSlopes
end G
end PadicSections
