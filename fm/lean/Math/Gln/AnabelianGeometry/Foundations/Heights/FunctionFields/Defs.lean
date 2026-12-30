import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G
namespace Sa

open B Classical

noncomputable section

section
variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
def placeOrder₅ (V : HPlace k F) (f : F) : ℤ := if h : f ≠ 0 ∧ ∃ D, IsDivOf k F f D then h.2.choose V else 0
def ht (f : F) : ℤ := ∑ᶠ V : HPlace k F, max (-placeOrder₅ k V f) 0
def localIntersectionOrder (V : HPlace k F) (u w : F) : ℤ := placeOrder₅ k V (u - w) - min (placeOrder₅ k V u) 0 - min (placeOrder₅ k V w) 0
def IsDerivationPoleBound (D : Derivation k F F) (c : HDiv k F) : Prop := D ≠ 0 ∧ ∀ (V : HPlace k F) u, u ∈ V.1 → D u ≠ 0 → -c V ≤ placeOrder₅ k V (D u)
def ch (c : HDiv k F) (S : Finset (HPlace k F)) : ℤ := c.deg + S.card
def cr (a b c d : F) : F := (a - c) * (b - d) / ((a - d) * (b - c))
def LattesDoublingMap (l x : F) : F := (x ^ 2 - l) ^ 2 / (4 * x * (x - 1) * (x - l))
def IsIteratedPreimage (l : F) (n : ℕ) (x b : F) : Prop := (∀ i < n, (LattesDoublingMap l)^[i] x ∉ ({0, 1, l} : Set F)) ∧ (LattesDoublingMap l)^[n] x = b
def truncatedPlaceOrder (V : HPlace k F) (l x : F) : ℤ := if x = 0 then placeOrder₅ k V l else max 0 (min (placeOrder₅ k V x) (placeOrder₅ k V l))
end
def ForallOddCharFunctionField (P : ∀ (_ : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], Prop) : Prop :=
  ∀ (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] [CharP k p], p.Prime → p ≠ 2 → IsAlgClosed k → IsFunField k F → P p k F
def PrincipalDivisorDegreeZero₇ : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => (∀ f : F, f ≠ 0 → ∃ D, IsDivOf k F f D ∧ D.deg = 0 ∧ ∀ V, D V = placeOrder₅ k V f) ∧ (∀ V : HPlace k F, V.deg = 1) ∧ (∀ f : F, ht k f = 0 ↔ f ∈ Set.range (algebraMap k F)) ∧
  ∀ u w : F, u ≠ w → (∀ V, 0 ≤ localIntersectionOrder k V u w) ∧ {V | localIntersectionOrder k V u w ≠ 0}.Finite ∧ ∑ᶠ V, localIntersectionOrder k V u w = ht k u + ht k w
def DerivationExistsAndKernel : Prop := ForallOddCharFunctionField fun p k F _ _ _ => (∃ (D : Derivation k F F) (c : _), IsDerivationPoleBound k D c) ∧ ∀ D : Derivation k F F, D ≠ 0 → ∀ u, D u = 0 ↔ ∃ w, u = w ^ p
def TameUnramifiedOffFinite : Prop := ForallOddCharFunctionField fun p k F _ _ _ => ∀ (E : Type) [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] (π : HPlace k E → HPlace k F) (D : Derivation k F F) (c : _) (S : Finset _),
  (∀ W, (π W).1 = W.1.comap (algebraMap F E)) → IsDerivationPoleBound k D c → (∀ W t, IsUnif (π W) t → ¬ (p : ℤ) ∣ placeOrder₅ k W (algebraMap F E t) ∧ (π W ∉ S → placeOrder₅ k W (algebraMap F E t) = 1)) →
  (∀ f, ht k (algebraMap F E f) = Module.finrank F E * ht k f) ∧ ∃ (D' : Derivation k E E) (c' : _) (S' : Finset _), IsDerivationPoleBound k D' c' ∧ (∀ f, D' (algebraMap F E f) = algebraMap F E (D f)) ∧ (∀ W, W ∈ S' ↔ π W ∈ S) ∧
    ch k c' S' = Module.finrank F E * ch k c S
def DerivationHeightBound : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ (D : Derivation k F F) c S (u : F), IsDerivationPoleBound k D c → D u ≠ 0 → ((∀ V ∉ S, 4 ∣ placeOrder₅ k V u ∧ 4 ∣ placeOrder₅ k V (u - 1)) → ht k u ≤ 4 * ch k c S) ∧
  ∀ w, D w = 0 → (∀ V ∉ S, localIntersectionOrder k V u w ≠ 1) → ht k w ≤ 2 * ch k c S + 3 * ht k u
def DerivationHeightBound₂ : Prop := ForallOddCharFunctionField fun p k F _ _ _ => ∀ (D : Derivation k F F) c S (X d : F) (a j : ℕ), IsDerivationPoleBound k D c → 0 ≤ ch k c S → D d ≠ 0 → (j ≠ 0 → D X ≠ 0) → X ≠ d ^ p ^ (a + j) →
  (∀ V ∉ S, 4 ∣ placeOrder₅ k V X ∧ 4 ∣ placeOrder₅ k V (X - 1) ∧ 2 ∣ localIntersectionOrder k V X (d ^ p ^ (a + j))) → ht k X ≤ 4 * p ^ a * (ch k c S + p ^ a * ht k d) ∧ (j ≠ 0 → p ^ (a + j) * ht k d ≤ 14 * ch k c S)
def LtH : Prop := ∃ C : ℤ, ForallOddCharFunctionField fun _ k F _ _ _ => ∀ l x : F, l ≠ 0 → l ≠ 1 → x ∉ ({0, 1, l} : Set F) → |ht k (LattesDoublingMap l x) - 4 * ht k x| ≤ C * ht k l ∧ LattesDoublingMap (1 - l) (1 - x) = 1 - LattesDoublingMap l x ∧ LattesDoublingMap l⁻¹ (x / l) = LattesDoublingMap l x / l ∧
  ∀ x', x' ∉ ({0, 1, l} : Set F) → (LattesDoublingMap l x' = LattesDoublingMap l x ↔ x' = x ∨ x' = l / x ∨ x' = (x - l) / (x - 1) ∨ x' = l * (x - 1) / (x - l))
def TruncatedOrderTentMap : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ (V : HPlace k F) (l x : F), 0 < placeOrder₅ k V l → x ∉ ({0, 1, l} : Set F) → truncatedPlaceOrder k V l (LattesDoublingMap l x) = min (2 * truncatedPlaceOrder k V l x) (2 * placeOrder₅ k V l - 2 * truncatedPlaceOrder k V l x) ∧
  truncatedPlaceOrder k V l (l / x) = placeOrder₅ k V l - truncatedPlaceOrder k V l x ∧ truncatedPlaceOrder k V l ((x - l) / (x - 1)) = truncatedPlaceOrder k V l x
def TnC : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ (l b : F) (n : ℕ), 0 < ht k l → (∀ V, 0 < placeOrder₅ k V l → ∀ r, {x | IsIteratedPreimage l n x b ∧ truncatedPlaceOrder k V l x = r}.ncard ≤ 2 ^ (n + 1)) ∧
  (b ∈ ({0, 1, l} : Set F) → ∀ V x, 0 < placeOrder₅ k V l → IsIteratedPreimage l n x b → placeOrder₅ k V l ∣ 2 ^ n * truncatedPlaceOrder k V l x) ∧ ∀ A : Finset F, 5 ≤ n → (∀ x ∈ A, IsIteratedPreimage l n x b) → 4 ^ n ≤ 4 * A.card → ∃ x ∈ A, ht k l ≤ 64 * ht k x
def SaFn : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ l : F, 0 < ht k l → {x | ∃ n, ∃ b ∈ ({0, 1, l} : Set F), IsIteratedPreimage l n x b}.Finite
def CrossRatioHeightBound : Prop := ForallOddCharFunctionField fun _ k F _ _ _ => ∀ a b c d : F, ht k (cr a b c d) ≤ 2 * (ht k a + ht k b + ht k c + ht k d) ∧ ∀ n : ℕ, ht k (a ^ n) = n * ht k a
def DerivationHeightBoundReduction : Prop := PrincipalDivisorDegreeZero₇ → DerivationHeightBound
def HeightBoundReduction : Prop := PrincipalDivisorDegreeZero₇ → DerivationExistsAndKernel → DerivationHeightBound → DerivationHeightBound₂
def TentMapHeightReduction : Prop := PrincipalDivisorDegreeZero₇ → LtH → TruncatedOrderTentMap → TnC
def FnOf : Prop := PrincipalDivisorDegreeZero₇ → LtH → TruncatedOrderTentMap → TnC → SaFn

end

end Sa
end G
end PadicSections
