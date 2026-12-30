import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Defs
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def LiftWellDefinedSection : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Finite M] → ∀ Ω : Set G, IsCompact Ω → ∀ φ ∈ SchwartzModule.sub M N J0 lam, (∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) →
    ∀ᶠ l in atTop,
      (∀ ω ∈ Ω, ∀ j : J, SchwartzLifting.s J σ v t l Ω φ (ω * t ^ l * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (v ⊗ₜ[O] φ ω)) ∧
      SchwartzLifting.s J σ v t l Ω φ ∈ SchwartzLifting.A M J σ ∧ SchwartzLifting.e N J t l ell (SchwartzLifting.s J σ v t l Ω φ) = φ

def LiftWellDefined : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Finite M] → ∀ Ω : Set G, IsCompact Ω → ∀ φ ∈ SchwartzModule.sub M N J0 lam, (∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) →
    ∀ᶠ l in atTop,
      (∀ ω ∈ Ω, ∀ j : J, SchwartzLifting.s J σ v t l Ω φ (ω * t ^ l * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (v ⊗ₜ[O] φ ω)) ∧
      SchwartzLifting.s J σ v t l Ω φ ∈ SchwartzLifting.A M J σ

def ProjectionLiftEqSelf : Prop := LiftWellDefined →
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Finite M] → ∀ Ω : Set G, IsCompact Ω → ∀ φ ∈ SchwartzModule.sub M N J0 lam, (∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) →
    ∀ᶠ l in atTop, SchwartzLifting.e N J t l ell (SchwartzLifting.s J σ v t l Ω φ) = φ

def LiftSectionOfParts : Prop := LiftWellDefined → ProjectionLiftEqSelf → LiftWellDefinedSection

end ArtinAllFieldsProofs.P3_11
