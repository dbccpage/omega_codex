import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter Topology

section groups
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def Cuts.IsProP (p : ℕ) (y : G) : Prop := Tendsto (fun m : ℕ => y ^ p ^ m) atTop (𝓝 1)

def Cut.edgeElements (Γ : Cut G) : Set G :=
  {x | ∃ e d, x ∈ procyclicClosure (d * Γ.loop (.inl (e, false)) * d⁻¹)}

structure Cut.IsRigid (Γ : Cut G) : Prop where
  vertex : ∀ v w d, (∀ x ∈ Γ.group v, d * x * d⁻¹ ∈ Γ.group w) → v = w ∧ d ∈ Γ.group v
  flag : ∀ v f d, ∀ x ∈ Γ.group v, x ≠ 1 → x ∈ procyclicClosure (d * Γ.loop f * d⁻¹) →
    ∃ f', Γ.vertex f' = v ∧ ∃ d' ∈ Γ.group v,
      procyclicClosure (d * Γ.loop f * d⁻¹) = procyclicClosure (d' * Γ.loop f' * d'⁻¹)
  malnormal : ∀ f f' d, ∀ x ∈ procyclicClosure (Γ.loop f), x ≠ 1 → x ∈ procyclicClosure (d * Γ.loop f' * d⁻¹) →
    f.map Prod.fst id = f'.map Prod.fst id ∧ (f = f' → d ∈ procyclicClosure (Γ.loop f))
  exists_proP : ∀ f (p : ℕ), p.Prime → ∃ y ∈ procyclicClosure (Γ.loop f), y ≠ 1 ∧ Cuts.IsProP p y

end groups

namespace Extension
variable {K : Type} [Field K] (X : Extension K)

def periodic (p : ℕ) : Set X.Δ := {y | Cuts.IsProP p y ∧ X.IsPeriodic y}

def HasModelNear [NumberField K] (v : Place K) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : Algebra K k) (_ : Algebra (v.adicCompletion K) k),
    IsScalarTower K (v.adicCompletion K) k ∧ FiniteDimensional (v.adicCompletion K) k ∧
      Nonempty (X.Model k)

end Extension

namespace Cuts

def Rigidity : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (Γ : Cut G), Γ.IsRigid

def Contraction : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (Γ : Cut G) (S : Set Γ.Edge),
    ∃ (Γ' : Cut G) (i : Γ'.Edge ≃ S) (j : Γ'.Leg ≃ Γ.Leg),
      (∀ e, IsConj (Γ'.loop (.inl (e, false))) (Γ.loop (.inl (i e, false)))) ∧
      ∀ l, IsConj (Γ'.loop (.inr l)) (Γ.loop (.inr (j l)))

def KeptCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (Γ : Cut X.Δ),
    X.IsHyperbolic → p ≠ 2 → X.IsCut Γ → (X.periodic p).Nonempty → X.periodic p ⊆ Γ.edgeElements →
    ∃ Γ', X.Keeps Γ' ∧ X.periodic p ⊆ Γ'.edgeElements

def PeriodicOfKept : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (Γ : Cut X.Δ), X.Keeps Γ →
    ∀ y ∈ Γ.edgeElements, y ≠ 1 → X.IsPeriodic y

def PrimaryPeriodic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.HasFiniteOrbit →
    ∃ p : ℕ, p.Prime ∧ (X.periodic p).Nonempty

def PeriodicOfDegenerate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ p : ℕ) [Fact ℓ.Prime] [Fact p.Prime],
    X.IsHyperbolic → X.IsHodgeTate → (∀ᶠ v in cofinite, X.WeightsAt v) → ¬ X.Nondegenerate ℓ →
    (X.periodic p).Nonempty

def LocalCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (v : Place K),
    X.IsHyperbolic → p ≠ 2 → (p : 𝓞 K) ∈ v.asIdeal → X.HodgeTateAt p → X.WeightsAt v →
    (X.periodic p).Nonempty → ∃ Γ, X.IsCut Γ ∧ X.periodic p ⊆ Γ.edgeElements

def VertexNormalizers : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (Γ : Cut X.Δ), X.IsHyperbolic →
    X.IsHodgeTate → (∀ᶠ v in cofinite, X.WeightsAt v) → X.Keeps Γ →
    ∀ v, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (X' : Extension L),
      Nonempty (X.VertexNormalizer Γ v X') ∧ X'.IsHyperbolic ∧ X'.IsHodgeTate ∧
      (∀ᶠ w in cofinite, X'.WeightsAt w) ∧ ∀ p, X.periodic p ⊆ Γ.edgeElements → X'.periodic p = ∅

def NoPeriodicOdd : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (v : Place K),
    X.IsHyperbolic → p ≠ 2 → (p : 𝓞 K) ∈ v.asIdeal → X.HasModelNear v → X.periodic p = ∅

def NoPeriodicTwo : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Model K →
    X.periodic 2 = ∅

def KeptOfDegenerate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    X.IsHodgeTate → (∀ᶠ v in cofinite, X.WeightsAt v) → ¬ X.Nondegenerate ℓ →
    ∃ (p : ℕ) (Γ : Cut X.Δ), p.Prime ∧ X.Keeps Γ ∧ X.periodic p ⊆ Γ.edgeElements

def NondegenerateOfCurvePlace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    X.IsHodgeTate → (∀ᶠ v in cofinite, X.WeightsAt v) →
    ∀ v ∈ X.curvePlaces, (2 : 𝓞 K) ∉ v.asIdeal → X.Nondegenerate ℓ

def NondegenerateOfCoinvariants : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime], X.IsHyperbolic →
    (∀ᶠ v in cofinite, X.WeightsAt v) → (∀ (Y : X.Level) (V : Y.Layer ℓ), ¬ HasCoinvariants V.ρ) →
    X.Nondegenerate ℓ

def NodalOfDegenerate : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    (∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
      (∀ᶠ v in cofinite, X.WeightsAt v) → X.Nondegenerate ℓ → X.IsCurve) →
    ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.IsHodgeTate →
      (∀ᶠ v in cofinite, X.WeightsAt v) → ¬ X.Nondegenerate ℓ → X.IsNodalCurve

def NodalIsNotCurveAt : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (v : Place K), X.IsHyperbolic →
    X.HasModelNear v → ¬ X.IsNodalCurve

def FiniteOrbits : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    (X.IsNodalCurve → X.HasFiniteOrbit) ∧ (X.Model K → ¬ X.HasFiniteOrbit)

end Cuts
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
