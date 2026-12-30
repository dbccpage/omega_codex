import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.LiftStatements
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def LiftIndepOfCompactSet : Prop := LiftWellDefinedSection →
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Finite M] → ∀ Ω Ω' : Set G, IsCompact Ω → IsCompact Ω' → Ω ⊆ Ω' →
    ∀ φ ∈ SchwartzModule.sub M N J0 lam, (∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) →
    ∀ᶠ l in atTop, SchwartzLifting.s J σ v t l Ω φ = SchwartzLifting.s J σ v t l Ω' φ

def LiftTranslationEquivariant : Prop := LiftWellDefinedSection →
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell →
    [Finite M] → ∀ (g : G) (Ω : Set G), IsCompact Ω → ∀ φ ∈ SchwartzModule.sub M N J0 lam, (∀ x, φ x ≠ 0 → x ∈ Ω * (N : Set G)) →
    ∀ᶠ l in atTop, SchwartzLifting.s J σ v t l ((fun y => g * y) '' Ω) (fun x => φ (g⁻¹ * x)) = fun x => SchwartzLifting.s J σ v t l Ω φ (g⁻¹ * x)

end ArtinAllFieldsProofs.P3_11
