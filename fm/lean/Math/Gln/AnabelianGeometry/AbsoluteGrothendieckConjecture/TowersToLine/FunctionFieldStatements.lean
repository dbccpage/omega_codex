import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CoveringStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology
noncomputable section

def HyperplanePointSet (k : Type) {M Ω : Type} [Field k] [Field M] [Field Ω] [Algebra k M] [Algebra k Ω] {n : ℕ} (g : Fin n → M)
    (θ : Fin n → Ω) : Set (M →ₐ[k] Ω) := {φ | ∑ j, θ j * φ (g j) = 0}
def IsDer {Ω : Type} [Field Ω] (C L : Subfield Ω) (D : Ω → Ω) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b ∧ D (a * b) = a * D b + b * D a) ∧ C ≤ L ∧ ∀ c ∈ C, D c = 0

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

def ConstantClassDimensionBound : Prop := ∀ (k' : Type) [Field k'] [CharZero k'] [IsAlgClosed k'] [Algebra k k'],
    ∃ (M' : Type) (_ : Field M') (_ : Algebra (RatFunc k') M') (_ : FiniteDimensional (RatFunc k') M')
      (_ : Algebra k' M') (_ : IsScalarTower k' (RatFunc k') M') (ι : M →+* M'), IsConstExt k k' ι

def OrbitCountBound : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n m : ℕ)
    (g : Fin n → M) (θ : Fin n → Ω) (f : Fin m → M), AlgebraicIndependent k θ → LinearIndependent k f → 0 < m →
    Submodule.span k (Set.range f) = Submodule.span k (Set.range g) →
    (HyperplanePointSet k g θ).Finite ∧ ((HyperplanePointSet k g θ).ncard : ℤ) = sysDeg k f ∧
      ∀ φ ∈ HyperplanePointSet k g θ, ∀ L : Subfield Ω, (∀ c : k, algebraMap k Ω c ∈ L) → (∀ j, θ j ∈ L) →
        ∀ a : M, isAlgebraicOverSubfield L (φ a)

def HyperplaneSectionPullback : Prop := ∀ (M' : Type) [Field M'] [Algebra (RatFunc k) M'] [FiniteDimensional (RatFunc k) M']
    [Algebra k M'] [IsScalarTower k (RatFunc k) M'] (ι : M →ₐ[RatFunc k] M') (m m' : ℕ) (f : Fin m → M)
    (f' : Fin m' → M'), 0 < m → LinearIndependent k f → LinearIndependent k f' →
    (∀ i, ι (f i) ∈ Submodule.span k (Set.range f')) →
    (Module.finrank (RatFunc k) M' : ℤ) * sysDeg k f ≤ (Module.finrank (RatFunc k) M : ℤ) * sysDeg k f'

def ChainStatement : Prop := ∀ (Ω : Type) [Field Ω] (φ : M →+* Ω) (C L : Subfield Ω) (D : Ω → Ω), IsDer C L D →
    (∀ c : k, φ (algebraMap k M c) ∈ C) → (∀ a, φ a ∈ L) →
    ∀ a : M, D (φ a) = φ (dx k M a) * D (φ (algebraMap (RatFunc k) M RatFunc.X))

def HyperplanePointsTendToPlace : Prop := ∀ (Ω : Type) [NontriviallyNormedField Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (n : ℕ) (g : Fin n → M) (θ : Fin n → Ω) (J : Set (Fin n)) (b : Place k M) (η : ℕ → k) (s : ℕ → Fin n → k)
    (𝒰 : Ultrafilter ℕ), AlgebraicIndependent k θ → (∃ j ∈ J, g j ≠ 0) →
    (∃ l, l ∉ J ∧ ∀ j ∈ J, b.1.valuation (g j) < b.1.valuation (g l)) →
    (∀ N, η N ≠ 0 ∧ ∀ j, (j ∈ J → s N j = 1) ∧ (j ∉ J → s N j = η N)) →
    Tendsto (fun N => ‖algebraMap k Ω (η N)‖) 𝒰 (𝓝 0) →
    ∃ φ : ℕ → (M →ₐ[k] Ω), (∀ᶠ N in (𝒰 : Filter ℕ), φ N ∈ HyperplanePointSet k (fun j => s N j • g j) θ) ∧
      ∀ a : M, b.1.valuation a < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0)

def HyperplaneResidueSumZero : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n : ℕ)
    (f : Fin n → M) (θ : Fin n → Ω), AlgebraicIndependent k θ → f ≠ 0 → (∀ j, f j ∈ WW (0 : Dv k M)) →
    (HyperplanePointSet k f θ).Finite ∧ (∀ φ ∈ HyperplanePointSet k f θ, ∑ l, θ l * φ (dx k M (f l)) ≠ 0) ∧
      ∀ i j, ∑ᶠ φ ∈ HyperplanePointSet k f θ, φ (f i * f j) / ∑ l, θ l * φ (dx k M (f l)) = 0

def RegularityStatement : Prop := ∀ (C : Type) [Field C] [CharZero C] [IsAlgClosed C] [Algebra k C] (R : Type) [Field R]
    [Algebra (RatFunc C) R] [FiniteDimensional (RatFunc C) R] [Algebra C R] [IsScalarTower C (RatFunc C) R]
    (Ω : Type) [Field Ω] [Algebra C Ω] (ι : R →ₐ[C] Ω) (φ : M →+* Ω) (C' L : Subfield Ω) (D : Ω → Ω),
    (∀ c : k, φ (algebraMap k M c) = algebraMap C Ω (algebraMap k C c)) → (∀ c : C, algebraMap C Ω c ∈ C') →
    IsDer C' L D → (∀ a, φ a ∈ L) → (∀ r, ι r ∈ L) → (∃ (a : M) (r : R), φ a = ι r ∧ Transcendental C r) →
    D (ι (algebraMap (RatFunc C) R RatFunc.X)) ≠ 0 → ∀ g ∈ WW (0 : Dv k M),
    ∀ (P : Place C R) (t : R) (O : ValuationSubring Ω), IsUnif P t → O.comap (ι : R →+* Ω) = P.1 →
      O.valuation (φ g * D (φ (algebraMap (RatFunc k) M RatFunc.X)) /
        D (ι (algebraMap (RatFunc C) R RatFunc.X)) * ι (t / dx C R t)) < 1
end

def LimitProperties : Prop := ∀ (K Ω : Type) [Field K] [NormedField Ω] (φ : ℕ → (K →+* Ω)) (𝒰 : Ultrafilter ℕ),
    ∃ O : ValuationSubring K, ∀ a : K, (a ∈ O ↔ ∃ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ B) ∧
      (O.valuation a < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0))

end
end AbsoluteGrothendieck.TowerFormsPoints
