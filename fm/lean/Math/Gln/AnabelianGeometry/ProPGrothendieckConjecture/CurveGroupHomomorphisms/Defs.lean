import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
def ACv (P : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
    (L : IntermediateField K Ω), Set (ValuationSubring L) → Prop) : Prop :=
  ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
    [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → P K Ω L C
def RestrictionToConstantsOpenSurjective : Prop := ACv fun K Ω _ _ _ _ _ L _ => IsGalois L Ω ∧ IsClosed (Ge L : Set (Ω ≃ₐ[L] Ω)) ∧ (Ge L).Normal ∧
  (∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, ∃ s : Ω ≃ₐ[L] Ω, ∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧
  ∀ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∃ c : Finset (algebraicClosure K Ω), ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω,
    (∀ x ∈ c, σ x = x) → ∃ s ∈ U, ∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)
def GaloisActsOnTower : Prop := ACv fun K Ω _ _ _ _ _ L _ => ∀ (G : Type) [Group G] [TopologicalSpace G] (h : Ge L →* G) T e, Function.Surjective h →
  (h.ker.map (Ge L).subtype).Normal → Rep L h T e → ∀ s : Ω ≃ₐ[L] Ω,
  ∃ (σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω) (τ : RingAut T.KK) (κ : MulAut G), T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧
    (∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧ ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = κ (h x)
def isFieldOfKernel {k M Ω G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Field Ω] [Algebra k Ω] [Algebra M Ω] [Group G] [TopologicalSpace G]
    (π : (Ω ≃ₐ[M] Ω) →* G) (T : BranchedGaloisCover k G) (e : T.KK →ₐ[k] Ω) : Prop :=
  (∀ x, x ∈ Set.range e ↔ ∀ s ∈ π.ker, s x = x) ∧ ∀ s z, e (T.af (π s) z) = s (e z)
def ForallFunctionFieldQuotients (P : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M Ω : Type) [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G], Finset (Place k M) → ((Ω ≃ₐ[M] Ω) →* G) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M Ω : Type) [Field M] [Algebra k M] [Field Ω] [Algebra k Ω] [Algebra M Ω]
    [IsScalarTower k M Ω] [IsAlgClosure M Ω]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (S : Finset (Place k M)) (π : (Ω ≃ₐ[M] Ω) →* G) (n : ℕ), IsFunctionFieldOfGenus k M n → P p k M Ω G S π
def LevelHasCompletedGroup : Prop := ForallFunctionFieldQuotients fun p _ k _ _ _ _ Ω _ _ _ _ _ G _ _ _ S π => p ≠ 2 → Nonempty (k →+* Qb p) → CurveSurfaceGroup.Grp p S π →
  ∀ (T : BranchedGaloisCover k G) (e : T.KK →ₐ[k] Ω) (V : Subgroup G) (m : ℕ), isFieldOfKernel π T e → IsOpen (V : Set G) → V.Normal → 2 ≤ m → IsFunctionFieldOfGenus k (fx k T.af V) m → Lev p T V
def NonabelianTowerGenusGrowth : Prop := ForallFunctionFieldQuotients fun p _ k _ _ _ _ Ω _ _ _ _ _ G _ _ _ S π => p ≠ 2 → Nonempty (k →+* Qb p) → CurveSurfaceGroup.Grp p S π → (∃ x y : G, x * y ≠ y * x) →
  ∀ (T : BranchedGaloisCover k G) (e : T.KK →ₐ[k] Ω), isFieldOfKernel π T e → ∃ (V : Subgroup G) (m : ℕ), IsOpen (V : Set G) ∧ 2 ≤ m ∧ IsFunctionFieldOfGenus k (fx k T.af V) m
def CurveWithDoubleCoverExists : Prop := ∀ (F : Type) [Field F] [CharZero F] (g : ℕ), ∃ (K Ω : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
  (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (_ : CharZero (algebraicClosure K Ω)) (_ : IsAlgClosed (algebraicClosure K Ω))
  (M L : IntermediateField K Ω), M ≤ L ∧ Cv M ∅ ∧ Cv L ∅ ∧ IsFunctionFieldOfGenus (algebraicClosure K Ω) (CurvesBelowTowersStatements.GeometricFunctionField M) g ∧ relfinrank (CurvesBelowTowersStatements.GeometricFunctionField M) (CurvesBelowTowersStatements.GeometricFunctionField L) = 2
end ProPGrothendieck
