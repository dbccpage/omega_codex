import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Defs
namespace AbsoluteGrothendieck.BirationalSectionLocalPoints
open AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

abbrev Kb (k K : Type) [Field k] [Field K] [Algebra k K] : Type := algebraicClosure k (AlgebraicClosure K)
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
  (s : (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
def IsSec : Prop := Continuous s ∧ ∀ g (x : Kb k K), s g (x : AlgebraicClosure K) = (g x : Kb k K)
def IsKummerClassAtSection (f : K) (x : Hat k) : Prop := ∀ M : ℕ+, ∃ (α : AlgebraicClosure K) (β : Kb k K),
  α ^ (M : ℕ) = algebraMap K _ f ∧ β ^ (M : ℕ) = algebraMap k _ (x.1 M : k) ∧
    ∀ g, s g α * (β : AlgebraicClosure K) = (g β : Kb k K) * α
def ValD : Prop := ∀ f : K, f ∉ Set.range (algebraMap k K) → ∃ f' : K, (f' = f ∨ f' = f⁻¹) ∧ ∃ B : Set k,
  (∀ P : MvPolynomial (Fin (Module.finrank ℚ k)) ℚ,
    (∀ b ∈ B, MvPolynomial.eval (fun i => (Module.finBasis ℚ k).repr b i) P = 0) → P = 0) ∧
  ∀ b ∈ B, ∃ x, IsKummerClassAtSection s (f' - algebraMap k K b) x ∧ Val x
def LocPt (p : ℕ) [Fact p.Prime] (σ : k →+* PadicAlgCl p) (O : ValuationSubring K)
    (y : O →+* PadicAlgCl p) : Prop :=
  (∀ x : O, ¬ IsUnit x → y x = 0) ∧
  (∀ c : k, ∃ h : algebraMap k K c ∈ O, y ⟨_, h⟩ = σ c) ∧
  ∀ (a : ℕ) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (ζ : PadicAlgCl p), FiniteDimensional ℚ_[p] E →
    ζ ∈ E → IsPrimitiveRoot ζ (p ^ (a + 1)) → (∀ c : k, σ c ∈ E) →
    ∀ (f : O) (x : Hat k) (M : ℕ+), (M : ℕ) = p ^ (a + 1) → y f ≠ 0 → IsKummerClassAtSection s f x →
      ∃ w ∈ E, σ (x.1 M : k) = y f * w ^ (M : ℕ)
end

def KummerClassExists : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
  (s : (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)), IsSec s →
  ∀ f : K, f ≠ 0 → ∃ x, IsKummerClassAtSection s f x
def EigenbasisWeightCount : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
  (s : (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)), IsSec s →
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ σ : k →+* PadicAlgCl p, ∃ O y, LocPt s p σ O y ∧
    ∀ O' y', LocPt s p σ O' y' → O' = O ∧ ∀ x h h', y' ⟨x, h'⟩ = y ⟨x, h⟩
def LocalPointRationality : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
  (s : (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)), IsSec s →
  ∀ (p : ℕ) [Fact p.Prime] (σ : k →+* PadicAlgCl p) O y, LocPt s p σ O y →
    ∀ f, y f ∈ IntermediateField.adjoin ℚ_[p] (Set.range σ)
def LocalPointsRationalPlace : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K]
  (s : (Kb k K ≃ₐ[k] Kb k K) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)), IsSec s →
  ValD s → ∃ (O : ValuationSubring K) (y : O →+* k), ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ σ : k →+* PadicAlgCl p, LocPt s p σ O (σ.comp y)
end
end AbsoluteGrothendieck.BirationalSectionLocalPoints
