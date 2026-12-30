import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BirationalSections.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements
namespace AbsoluteGrothendieck.BirationalSectionLocalPoints
open AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.LocalSteinbergForms
noncomputable section

abbrev Sec (k K : Type) [Field k] [Field K] [Algebra k K] : Type :=
  (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime]
def Over (ι : Kb k K →+* PadicAlgCl p) (τ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (g : Kb k K ≃ₐ[k] Kb k K) : Prop := ∀ x, ι (g x) = τ (ι x)
def Fix (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (f : AlgebraicClosure K) : Prop := ∀ τ ∈ E.fixingSubgroup, ∀ g, Over ι τ g → s g f = f
def SameKummerCocycleMod (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ)
    (f : AlgebraicClosure K) (x : PadicAlgCl p) : Prop :=
  ∃ (α : AlgebraicClosure K) (β : PadicAlgCl p), α ^ m = f ∧ β ^ m = x ∧
    ∀ τ ∈ E.fixingSubgroup, ∀ g, Over ι τ g → ∃ c : Kb k K, s g α = c * α ∧ τ β = ι c * β
end

def RhoProperty : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
  (∀ c : k, ι (algebraMap k _ c) ∈ E) →
  ∃ r : E.fixingSubgroup →* (Kb k K ≃ₐ[k] Kb k K), Continuous r ∧ ∀ τ, Over ι τ.1 (r τ)
def DensityStatement : Prop := ∀ (A : Type) [Field A] [IsAlgClosed A] (p : ℕ) [Fact p.Prime]
  (ι : A →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] E →
  ∀ z ∈ E, ∀ ε : ℝ, 0 < ε → ∃ x : A, ι x ∈ E ∧ ‖ι x - z‖ < ε
def ExistsNonPthPowerInCyclotomic : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
  FiniteDimensional ℚ_[p] E → ∀ ζ1 ∈ E, IsPrimitiveRoot ζ1 p → ∀ (a : ℕ) (ζ : PadicAlgCl p),
  IsPrimitiveRoot ζ (p ^ a) → ∃ x ∈ E, ∀ w ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {ζ}, w ^ p ≠ x
def LocalSahCyclotomicPowerTorsion : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : IntermediateField ℚ_[p] (PadicAlgCl p)),
  FiniteDimensional ℚ_[p] E → ∃ n : ℕ, 0 < n ∧ ∀ u ∈ E, u ≠ 0 →
    (∀ (a : ℕ) (ζ : PadicAlgCl p), IsPrimitiveRoot ζ (p ^ (a + 1)) →
      ∃ w ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {ζ}, u = w ^ p ^ (a + 1)) → u ^ n = 1
def KummerClassQuotient : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (s : Sec k K)
  (f g : K) (x y : Hat k), IsKummerClassAtSection s f x → IsKummerClassAtSection s g y → ∃ z, IsKummerClassAtSection s (f / g) z ∧ ∀ M, z.1 M = x.1 M / y.1 M
def K1_Cut : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ),
  IsSec s → FiniteDimensional ℚ_[p] E → (∀ c : k, ι (algebraMap k _ c) ∈ E) → 0 < m →
  ∀ f, f ≠ 0 → Fix s ι E f → ∃ x ∈ E, x ≠ 0 ∧ SameKummerCocycleMod s ι E m f x
def K2_Cut : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ),
  IsSec s → (∀ c : k, ι (algebraMap k _ c) ∈ E) → 0 < m →
  ∀ f x x', f ≠ 0 → x ≠ 0 → SameKummerCocycleMod s ι E m f x → SameKummerCocycleMod s ι E m f x' → ∃ w ∈ E, x' = x * w ^ m
def LocalClassFormalProperties : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ),
  IsSec s → 0 < m →
  (∀ f g x y, SameKummerCocycleMod s ι E m f x → SameKummerCocycleMod s ι E m g y → SameKummerCocycleMod s ι E m (f * g) (x * y)) ∧
  (∀ c : Kb k K, SameKummerCocycleMod s ι E m c (ι c)) ∧
  (∀ n f x, SameKummerCocycleMod s ι E (m * n) f x → SameKummerCocycleMod s ι E m f x) ∧
  (∀ E' f x, E ≤ E' → SameKummerCocycleMod s ι E m f x → SameKummerCocycleMod s ι E' m f x) ∧
  ∀ (f : K) (x : Hat k) (M : ℕ+), (M : ℕ) = m → IsKummerClassAtSection s f x →
    SameKummerCocycleMod s ι E m (algebraMap K _ f) (ι (algebraMap k _ (x.1 M : k)))
def LocalClassSteinbergRelation : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime]
  (s : Sec k K) (ι : Kb k K →+* PadicAlgCl p) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ) (ζ : E),
  IsSec s → (∀ c : k, ι (algebraMap k _ c) ∈ E) → 0 < m → IsPrimitiveRoot ζ m →
  ∀ (f g : AlgebraicClosure K) (x y : Eˣ), f ≠ 0 → g ≠ 0 → f + g = 1 → Fix s ι E f →
    SameKummerCocycleMod s ι E m f ((x : E) : PadicAlgCl p) → SameKummerCocycleMod s ι E m g ((y : E) : PadicAlgCl p) →
    CupZero p E m ζ (cls m x) (cls m y)
def LocEx_Cut : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (s : Sec k K),
  IsSec s → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ σ : k →+* PadicAlgCl p, ∃ O y, LocPt s p σ O y
def LocalPointUnique : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (s : Sec k K),
  IsSec s → ∀ (p : ℕ) [Fact p.Prime] (σ : k →+* PadicAlgCl p) O y O' y',
  LocPt s p σ O y → LocPt s p σ O' y' → O' = O ∧ ∀ x h h', y' ⟨x, h'⟩ = y ⟨x, h⟩
def NormArgumentArbitraryExponents : Prop := ∀ (k : Type) [Field k] [NumberField k] (B : Set k) (α : k → ℚ)
  (ξ : ∀ p : Nat.Primes, haveI := Fact.mk p.2; (k →+* PadicAlgCl p) → Option (PadicAlgCl p)),
  (∀ P : MvPolynomial (Fin (Module.finrank ℚ k)) ℚ,
    (∀ b ∈ B, MvPolynomial.eval (fun i => (Module.finBasis ℚ k).repr b i) P = 0) → P = 0) →
  (∀ b ∈ B, α b ≠ 0) →
  (∀ p : Nat.Primes, haveI := Fact.mk p.2; (p : ℕ) ≠ 2 → ∃ (n : ℕ) (γ : PadicAlgCl p), 0 < n ∧ ∀ b ∈ B,
    (∀ σ, ξ p σ ≠ some (σ b)) → ((α b : ℚ) : PadicAlgCl p) ^ n =
      γ * ∏ σ : k →+* PadicAlgCl p, ((ξ p σ).elim 1 fun z => z - σ b) ^ n) →
  (∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ∀ σ, ξ p σ = none) ∨
    ∃ y : k, ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → ∀ σ, ξ p σ = some (σ y)
end
end AbsoluteGrothendieck.BirationalSectionLocalPoints
