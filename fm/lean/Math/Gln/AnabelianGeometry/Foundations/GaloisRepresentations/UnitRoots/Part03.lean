import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.KummerElement
import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace UnitRootSeriesOnCovers

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) (X Y : Cv K) (C : Subgroup (HE.GK K × HE.GK K))
def ExistsCurvePairRepresentation (y : HE.Cl K) (m b f x₁ x₂ : ℕ) (u : HE.Cl K) : Prop := ∃ (X' Y' : Cv K) (a c : ℕ) (ρ : Y'.G →* _) (t : HE.GK K → EllAdicAlgClosure l) (α φ : HE.Cl K), f ∣ a ∧
  IsConstantFieldExtension₃ p X a X' ∧ IsConstantFieldExtension₃ p Y a Y' ∧ Rx p l Y' y θ (l ^ b) x₁ x₂ ρ ∧ (∀ g (g' : Y'.G), (g, g'.1) ∈ C → t g = (ρ g').val.trace) ∧ IsUnitRootKummerElement₂ p l 𝒪 r₀ X' a t α ∧
  Nat.Coprime c m ∧ φ ^ m = u ∧ φ ≠ 0 ∧ (α ^ ((p ^ f - 1) / m) * φ) ^ c ∈ ConstantFieldCompositum₄ p X
def PPm (m : ℕ) : Subgroup ((HE.Cl K)ˣ × (HE.Cl K)ˣ) := Subgroup.closure ({q | IsPowerInSubfield Y.F m q.1 ∧ IsPowerInSubfield X.F m q.2} ∪ {q | (q.2 : HE.Cl K) ∈ X.F ∧ ∃ y b f x₁ x₂,
  IsNonconstantExceptionalUnit p Y y ∧ ZerosHavePrimePowerOrder l Y y ∧ Lvl p l m b f x₁ x₂ ∧ (q.1 : HE.Cl K) = (ExponentPolynomial p (l ^ b) f x₁ x₂).eval₂ (ZMod.castHom (dvd_refl p) _) y ∧ ExistsCurvePairRepresentation p l 𝒪 r₀ θ X Y C y m b f x₁ x₂ q.2})
def IsFiniteExceptionalPlaceSet (S : Set (ValuationSubring X.F)) (B : ℕ) : Prop := S.Finite ∧ X.S ⊆ insert ⊤ S ∧ ∀ r e b f x₁ x₂ y, r.Prime → B < r → IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → Lvl p l (r ^ e) b f x₁ x₂ →
  ∃ u : (HE.Cl K)ˣ, IsSUnitOnCurve X S u ∧ ExistsCurvePairRepresentation p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u ∧ ∀ u' : (HE.Cl K)ˣ, (u' : HE.Cl K) ∈ X.F →
    ExistsCurvePairRepresentation p l 𝒪 r₀ θ X Y C y (r ^ e) b f x₁ x₂ u' → IsPowerInSubfield X.F (r ^ e) (u / u')
def P2 : Prop := ForallPlaceCurvePairData fun p l _ _ _ _ _ 𝒪 r₀ θ X Y C a => ∃ S B, 6 * l * p ^ (2 * a) ≤ B ∧ IsFiniteExceptionalPlaceSet p l 𝒪 r₀ θ X Y C S B

def P2s : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ S B, 6 * l * p ^ (2 * a) ≤ B → IsFiniteExceptionalPlaceSet p l 𝒪 r₀ θ X Y C S B → ∀ r e n₀ f, B < r → SL2FunctionAction.AuxiliaryPrimeCondition l p r e n₀ →
  f = orderOf (p : ZMod (l ^ n₀)) → ¬ r ^ (e + 1) ∣ p ^ f - 1 → 1 ≤ e → ∀ y : (HE.Cl K)ˣ, IsNonconstantExceptionalUnit p Y y → ZerosHavePrimePowerOrder l Y y → ∃ u : (HE.Cl K)ˣ, IsSUnitOnCurve X S u ∧ (y, u) ∈ PPm p l 𝒪 r₀ θ X Y C (r ^ e)

def P2e : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C _ => ∀ (X' Y' : Cv K) (C' : _) (a' m : ℕ), X'.IsAdmissibleCurve p a' → Y'.IsAdmissibleCurve p a' → Cor p l X' Y' C' → C' ≤ C → GeometricProLKernelSet p l Y ⊆ GeometricProLKernelSet p l Y' →
  X.F ≤ X'.F → Y.F ≤ Y'.F → (∀ w, Gd X'.F X'.S w → Gd X.F X.S w) → (∀ w, Gd Y'.F Y'.S w ↔ Gd Y.F Y.S w) →
  PPm p l 𝒪 r₀ θ X Y C m ≤ PPm p l 𝒪 r₀ θ X' Y' C' m ∧ ∀ q ∈ C, q.1 ∈ HE.barPart (K := K) p ⊤ → (∀ z, z ∈ X'.F ↔ q.1 z ∈ X'.F) → (∀ z, z ∈ Y'.F ↔ q.2 z ∈ Y'.F) →
    ∀ s ∈ PPm p l 𝒪 r₀ θ X' Y' C' m, (Units.map (q.2 : HE.Cl K →* HE.Cl K) s.1, Units.map (q.1 : HE.Cl K →* HE.Cl K) s.2) ∈ PPm p l 𝒪 r₀ θ X' Y' C' m

def Adt (jj : HE.Cl K ≃ₐ[X.F] HE.Cl X.F) (w : HE.Cl K) (B : ℕ) (W : CharacterSumRootsModLevel.LinePointClassData X.F) (ξ : Fin W.τ → Option (HE.Cl K)) : Prop := W.IsAdmissiblePointClassData p ∧ W.l = l ∧ l * p ≤ B ∧ X.S ⊆ insert ⊤ W.S ∧
  (∀ t, W.ξ t = (ξ t).map jj) ∧ (∀ u, IsSUnitOnCurve X W.S u → ∃ (c : kF (K := K) p) (n : Fin W.ρ → ℤ), u = c * ∏ j, (W.g j : HE.Cl K) ^ n j) ∧
  ∀ i, (∀ r, r.Prime → r ≠ l → r ≤ B → ¬ r ∣ (W.q ^ l ^ i - 1) / W.M₀) ∧ ∀ t t', (∀ e, l ^ e ∣ W.q ^ l ^ i - 1 →
    KummerCharactersAgreeUpToPower p l C e (ln w (ξ t) / ln w (ξ t')) (cl X W t i / cl X W t' i) 1) ∧ ∀ r, r.Prime → B < r → ∀ s : (HE.Cl K)ˣ × (HE.Cl K)ˣ,
      (s.1 : HE.Cl K) = ln w (ξ t) / ln w (ξ t') → (s.2 : HE.Cl K) = cl X W t i / cl X W t' i → s ∈ PPm p l 𝒪 r₀ θ X Y C (r ^ (W.q ^ l ^ i - 1).factorization r)



def P3a : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ (w : HE.Cl K) (τ : ℕ) (ξ : Fin τ → Option (HE.Cl K))
    (S : Set (ValuationSubring X.F)) (B : ℕ), IsLineWithRationalCusps p Y a w ξ → 6 * l * p ^ (2 * a) ≤ B → IsFiniteExceptionalPlaceSet p l 𝒪 r₀ θ X Y C S B →
    (⊤ : ValuationSubring X.F) ∉ S →
    ∀ f₁ i₁ M₀ : ℕ, 1 ≤ f₁ → (∀ i, ∃ n₀, ∀ j, ((p : ZMod (l ^ n₀)) ^ j = 1 ∨ (p : ZMod (l ^ n₀)) ^ j = -1) ↔ f₁ * l ^ i ∣ j) →
    M₀ ∣ p ^ (f₁ * l ^ i₁) - 1 →
    (∀ i r, r.Prime → r ≠ l → r ≤ B → ¬ r ∣ ((p ^ (f₁ * l ^ i₁)) ^ l ^ i - 1) / M₀) →
    (∃ ξ' : Fin τ → Option (HE.Cl K), CharacterSumRootsModLevel.Mob ξ ξ' ∧ ∀ t c, ξ' t = some c → c ^ (p ^ (f₁ * l ^ i₁)) = c) →
    ∀ jj : HE.Cl K ≃ₐ[X.F] HE.Cl X.F, ∃ (W : CharacterSumRootsModLevel.LinePointClassData X.F) (h : W.τ = τ), W.q = p ^ (f₁ * l ^ i₁) ∧ W.M₀ = M₀ ∧ W.S = S ∧
      Adt p l 𝒪 r₀ θ X Y C jj w B W (ξ ∘ Fin.cast h)


def Unq : Prop := ForallPlaceCurvePairData fun p l _ _ K _ _ 𝒪 r₀ θ X Y C a => ∀ (w : HE.Cl K) (B : ℕ) (W : CharacterSumRootsModLevel.LinePointClassData X.F)
    (ξ : Fin W.τ → Option (HE.Cl K)) (jj : HE.Cl K ≃ₐ[X.F] HE.Cl X.F),
    IsLineWithRationalCusps p Y a w ξ → IsFiniteExceptionalPlaceSet p l 𝒪 r₀ θ X Y C W.S B → Adt p l 𝒪 r₀ θ X Y C jj w B W ξ → CharacterSumRootsModLevel.ExponentLimitExistsStatement →
    {r : ℕ | r.Prime ∧ ∃ (i : ℕ) (u : (HE.Cl K)ˣ),
      ((1 : (HE.Cl K)ˣ), u) ∈ PPm p l 𝒪 r₀ θ X Y C (r ^ (W.q ^ l ^ i - 1).factorization r) ∧
      ¬ IsPowerInSubfield X.F (r ^ (W.q ^ l ^ i - 1).factorization r) u}.Finite

def SmallerCurveOfLinearFormDuality : Prop := SL2FunctionAction.LemS → LinearFormDualityZMod → BinomialPolynomialDegrees → P2s
def SmallerCurveReduction : Prop := P2s → P3a

end UnitRootSeriesOnCovers
end AffineCurveCorrespondences
end G
end PadicSections

end
