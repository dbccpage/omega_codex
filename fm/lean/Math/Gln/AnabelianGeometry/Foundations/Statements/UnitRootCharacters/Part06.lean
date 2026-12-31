import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AffineHyperplaneProduct

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

def PW : Prop := ∀ p b : ℕ, p.Prime → ∃ C : ℕ, ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Algebra k L] (g : ℤ) (t f : L) (D₀ D : B.HDiv k L), B.IsFunField k L → B.IsGenus k L g → g ≤ b →
  t ∈ B.LSp D₀ → 0 ≤ D₀ → D₀.deg ≤ b → (∀ y : L, y ^ p ≠ t) → D.deg + C < 0 → (∀ x, ∃ β : L, Og x (f - β ^ p) (-(p * D x))) → ∃ y : L, y ^ p = f
def UnitRootCharactersDef4 : Prop := ∀ p b : ℕ, p.Prime → ∃ C : ℕ, ∀ δ₁ : ℕ, ∃ f₀, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (L : Type) [Field L] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L) (H : L) (E : B.HDiv k L) a₀,
  f₀ ≤ f → T.IsBoundedTestData p b → C < T.δ → T.δ ≤ δ₁ → c.IsGeometricCurve T.g T.K0 T.om → H ≠ 0 → c.bl a₀ = T.a₀ → E a₀ = 0 → dvF k H a₀ = Nat.card ka - 2 →
  (∀ x, c.bl x ∈ T.Z → E x = 0 ∧ 0 ≤ dvF k H x ∧ b * dvF k H x ≤ (b - 1) * Nat.card ka + b) → (∀ x, c.bl x ∉ insert T.a₀ T.Z → dvF k H x = Nat.card ka * E (c.fr x) - E x) →
  ∀ F : Module.End k (B.LSp (c.K0 - E + Finsupp.single a₀ (T.δ - 1 : ℤ))), ∃ y : Fin T.m → k, ∀ w, (F w : L) = ∑ i, y i • c.C (H * algebraMap K L (T.e i) * w)
def UnitRootCharactersDef2 : Prop := ∀ p b : ℕ, p.Prime → ∃ f₀, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (ρ : Ide ka K →* kˣ) (n : ℕ), f₀ ≤ f → T.IsBoundedTestData p b → 1 ≤ n → n ≤ b → IsHecke T.Z ρ → (∀ u, ρ u ^ n = 1) →
  (∃ u D, IsIdDiv u D ∧ D.deg = 0 ∧ ρ u ≠ 1) → ∃ x ∉ insert T.a₀ T.Z, x.deg = 1 ∧ ρ (piE T.pi (Finsupp.single x 1)) ≠ 1
def Cx1 (ka K ka' K' : Type) [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] (m : ℕ) (bl : B.HPlace ka' K' → B.HPlace ka K) : Prop :=
  Nat.card ka' = Nat.card ka ^ m ∧ B.IsFunField ka' K' ∧ (∀ a, algebraMap K K' (algebraMap ka K a) = algebraMap ka' K' (algebraMap ka ka' a)) ∧
  Subfield.closure (Set.range (algebraMap K K') ∪ Set.range (algebraMap ka' K')) = ⊤ ∧ ∀ y, (bl y).1 = y.1.comap (algebraMap K K')
def HX1 (P : ∀ (_ : ℕ) (ka K ka' K' : Type) [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] (_ : ℕ) (_ : B.HPlace ka' K' → B.HPlace ka K)
    (_ : Finset (B.HPlace ka K)) (_ : Finset (B.HPlace ka' K')), Prop) : Prop := ∀ (p : ℕ) (ka K ka' K' : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [Field ka'] [Field K']
  [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] m bl Z Z', B.IsFunField ka K → Cx1 ka K ka' K' m bl → (∀ y, y ∈ Z' ↔ bl y ∈ Z) → P p ka K ka' K' m bl Z Z'
def BC0 : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (g : ℤ) (m : ℕ), B.IsFunField ka K → B.IsGenus ka K g → 1 ≤ m → ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K')
  (_ : Algebra ka' K') (_ : Algebra ka ka') (_ : Algebra K K'), ∃ bl, Cx1 ka K ka' K' m bl ∧ B.IsGenus ka' K' g ∧ (∀ y, y.deg * Nat.gcd m (bl y).deg = (bl y).deg ∧
    ∀ t, B.IsUnif (bl y) t → B.IsUnif y (algebraMap K K' t)) ∧ ∀ x, {y | bl y = x}.ncard = Nat.gcd m x.deg
def BCw : Prop := HX1 fun p ka _ _ _ _ _ _ _ _ _ _ m bl Z Z' => ∀ (l : ℕ) [Fact l.Prime] (t : _ → EllAdicAlgClosure l), IsNondegenerateTraceFamily p Z t →
  IsNondegenerateTraceFamily p Z' fun y => (Polynomial.dickson 1 ((Nat.card ka : EllAdicAlgClosure l) ^ (bl y).deg) (m * y.deg / (bl y).deg)).eval (t (bl y))
def BCu : Prop := HX1 fun p _ _ _ _ _ _ _ _ _ _ _ m bl Z Z' => ∀ (O : Type) [CommRing O] (π : O) α U, IsHausdorff (Ideal.span {π}) O → π ∣ (p : O) → IsIdeleClassCharacterWithValues π Z α U →
  ∃ U', IsIdeleClassCharacterWithValues π Z' (fun y => α (bl y) ^ (m * y.deg / (bl y).deg)) U' ∧ ∀ y ∈ Z', (bl y).deg = 1 → ∀ ex V, LcV (bl y) ex U V → VCb p V → ∃ ex' V', LcV y ex' U' V' ∧ IsNormTraceLift V V'
def J4 : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K → ∃ b : ℕ, ∀ m₁ : ℕ, ∃ m ≥ m₁, ∀ (ka' K' : Type) [Field ka'] [Field K']
  [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] bl, Cx1 ka K ka' K' m bl → ¬ p ^ b ∣ Nat.card (B.PicardZero ka' K')
def OEx : Prop := EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π => ∀ (k : Type) [Field k] [IsAlgClosed k] (r₀ : O →+* k) (f : ℕ), r₀ π = 0 → 1 ≤ f → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (h : O →+* O') (r' : O' →+* k),
  Function.Injective h ∧ r'.comp h = r₀ ∧ (Ideal.span {h π}).IsMaximal ∧ Finite (O' ⧸ Ideal.span {h π}) ∧ IsAdicComplete (Ideal.span {h π}) O' ∧ ∀ c : k, c ^ p ^ f = c → c ∈ r'.range
def G0Of : Prop := HeckeCharacterHasGaloisCharacter → AffineCurveCorrespondences.H9 → G0
def UnitRootCharactersDef5 : Prop := CzL → PW → UnitRootCharactersDef4
def UnitRootCharactersDef1 : Prop := CzE → CzL → G0 → TraceFormulaModP → UnitRootCharactersDef4 → GenIrr → UnitRootCharactersDef2 → TestDataUniformBound
def UnitRootCharactersDef3 : Prop := HeckeCharacterHasGaloisCharacter → BC0 → BCw → BCu → J4 → OEx → TestDataMainReduction

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
