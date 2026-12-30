import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Pre0 IsCyclotomicMarking)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
noncomputable section

def eC (M : ℕ+) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℕ))

def GeneratorsActOnRootsByExp : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L] (m : ℕ) (a : Fin m → ℂ),
    Function.Injective a →
    (∀ (c : ℂ) (V : Place ℂ L) (δ : L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, a i ≠ c) → LiesOver V (X - C c) →
      CurveFundamentalGroupGenerators.Keeps δ V → δ = 1) →
    ∃ g : Fin m → (L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, ∃ V : Place ℂ L, LiesOver V (X - C (a i)) ∧ CurveFundamentalGroupGenerators.Keeps (g i) V) ∧
      Subgroup.closure (Set.range g) = ⊤ ∧ (∃ V : Place ℂ L, LiesOverInfty V ∧ CurveFundamentalGroupGenerators.Keeps (List.ofFn g).prod V) ∧
      ∀ (i : Fin m) (M : ℕ+) (r : L), r ^ (M : ℕ) = algebraMap (RatFunc ℂ) L RatFunc.X - algebraMap ℂ L (a i) →
        g i r = algebraMap ℂ L (eC M) * r
def CanonicalGeneratorTuple : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K) (ζ : ℕ+ → Ω),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Sys ζ →
    ∃ ν : Fin (m + 1) → Geo K Ω, IsInertiaGeneratingTuple K y ν ∧ AreCanonicalGenerators K y ζ ν
def MarkingProperty : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : Geo K Ω →* F) (ζ : ℕ+ → Ω),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Grp K y π → Sys ζ →
    ∃ ν : Fin (m + 1) → Geo K Ω, AreCanonicalGenerators K y ζ ν ∧
      ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 (fun c : Fin (m + 1) => π (ν c))
def LineGroupMarkedForRootsOfUnity : Prop := ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (m : ℕ) (y : Fin (m + 2) → k) (ε : ℕ+ → Kb k), Cardinal.mk k ≤ Cardinal.continuum → Function.Injective y →
    IsEmbeddingOverBase k ι → Eps ε →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (pr : E →* AbsGaloisGroup₂ k)
      (x : Fin (m + 3) → E) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E), IsMarkedUnramifiedLineGroup pr ε x y ι π ∧
      Continuous pr ∧ Function.Surjective pr ∧ Pre0 pr.ker x ∧ IsCyclotomicMarking pr x

def Root_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R)
    (D : Finset ℂ) (d κ : ℂ) (g : G) (M : ℕ+) (r : R), CurveFundamentalGroupGenerators.Setup ρ x D → CurveFundamentalGroupGenerators.Loop ρ x d g → κ ≠ 0 →
    r ^ (M : ℕ) = κ • (x - algebraMap ℂ R d) → ρ g r = eC M • r
def ComplexCanonicalGeneratorTuple : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    [IsAlgClosure (RatFunc ℂ) Ω] (m : ℕ) (y : Fin m → ℂ), Function.Injective y →
    ∃ ν : Fin (m + 1) → Geo ℂ Ω, IsInertiaGeneratingTuple ℂ y ν ∧ AreCanonicalGenerators ℂ y (fun M : ℕ+ => algebraMap ℂ Ω (eC M)) ν
def Trans_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] (ε : ℕ+ → Kb k), Cardinal.mk k ≤ Cardinal.continuum →
    Eps ε → ∃ j : Kb k →+* ℂ, ∀ M : ℕ+, j (ε M) = eC M

end
end AbsoluteGrothendieck.PuncturedLineGroup
