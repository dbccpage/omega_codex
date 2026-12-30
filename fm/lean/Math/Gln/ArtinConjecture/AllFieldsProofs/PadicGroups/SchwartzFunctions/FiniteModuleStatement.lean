import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Defs
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Statement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def FiniteCoeffSchwartz : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (p : ℕ) [Fact p.Prime] {O V M : Type} [CommRing O] [Algebra ℤ_[p] O]
    [AddCommGroup V] [Module O V] [AddCommGroup M] [Module O M] (N J Jm J0 : Subgroup G) (t : G)
    (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J) (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O),
    SchwartzLifting.Hyp p N J Jm J0 t σ hJm hJ0 lam v ell → Finite M →
    ∀ (l : ℕ) (F : G → V ⊗[O] M), F ∈ SchwartzLifting.A M J σ → SchwartzLifting.e N J t l ell F ∈ SchwartzModule.sub M N J0 lam

def L1Join2 : Prop := FiniteCoeffSchwartz → LiftWellDefinedSection → LiftIndepOfCompactSet → LiftTranslationEquivariant → HomLiftCls → L1Lift

end ArtinAllFieldsProofs.P3_11
