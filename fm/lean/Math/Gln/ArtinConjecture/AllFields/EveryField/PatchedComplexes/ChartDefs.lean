import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Defs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory Polynomial _root_.ArtinAllFields.Cx
variable (p N : ℕ) {K ι : Type} (R : Type) [Field K] [NumberField K] [CommRing R]

def depth (w : Pl K) : ℕ := padicValNat p (Ideal.absNorm w.asIdeal - 1) / 2

variable (K) in
structure Gen where
  w : Pl K
  ϖ : (Af K)ˣ
  τ : (Af K)ˣ

structure Gen.Valid (g : Gen K) : Prop where
  tame : g.w ∉ wild p K
  ϖ_at : part {g.w} g.ϖ = g.ϖ
  ϖ_unif : IsSUnit ∅ (g.ϖ / unif g.w)
  τ_at : part {g.w} g.τ = g.τ
  τ_unit : IsSUnit ∅ g.τ
  τ_gen : ∀ u, IsSUnit ∅ u → ∃ (k : ℕ) (y : _), part {g.w} u = g.τ ^ k * y ^ p

def hk (J : Subgroup (GA K N)) (g : GA K N) : End (perm R J) := lin _ _ (Loc.hk R J J g)

def sph (Q : Set (Pl K)) : Subgroup (GA K N) := ⨅ w ∈ Q, (Loc.maxCompact _ _).comap (atPlace₂ w)

abbrev lat (Q : Set (Pl K)) : Rep.{0} R (GA K N) := perm R (sph N Q)

def latticeHecke (Q : Set (Pl K)) (w : Pl K) (i : Fin N) : lat N R Q ⟶ lat N R Q := hk N R _ (diag fun j => if j ≤ i then unif w else 1)

variable {R} (g : ι → Gen K) (η : ι → R[X])

structure IsChart (I : Ideal R) : Prop where
  inj : Function.Injective fun j => (g j).w
  valid : ∀ j, (g j).Valid p
  p_mem : (p : R) ∈ I
  coeff : ∀ j k, (η j).coeff k ∈ I
  deep : ∀ j, I ^ depth p (g j).w = ⊥

def iwQ : Subgroup (GA K N) := ⨅ j, (Loc.iwahoriSubgroupWithDiagonal _ ((Loc.units _).map (powMonoidHom (p ^ depth p (g j).w)))).comap (atPlace₂ (g j).w)

variable (R) in
def iwQDiagHeckeOperator (i : Fin N) (a : (Af K)ˣ) : End (perm R (iwQ p N g)) := hk N R _ (diag (Pi.mulSingle i a))

def chartRel : Set (perm R (iwQ p N g)) :=
  ⋃ (j) (i), Set.range (iwQDiagHeckeOperator p N R g i (g j).τ - 1 - aeval (iwQDiagHeckeOperator p N R g i (g j).ϖ - 1) (η j)).hom

def weylRel : Set (perm R (iwQ p N g)) := ⋃ (j) (s : GA K N) (_ : ∃ σ : Equiv.Perm (Fin N), s.val = σ.permMatrix _),
  Set.range (hk N R (iwQ p N g) (part {(g j).w} s) - 1).hom

abbrev chart : Rep.{0} R (GA K N) := quo _ (chartRel p N g η ∪ weylRel p N g)

def chartT (j : ι) (i : Fin N) : chart p N g η ⟶ chart p N g η := lin _ _ fun x => Submodule.Quotient.mk <|
  ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (diag fun k => if k ∈ I then (g j).ϖ else 1)).hom x.out

def chartComplex [Fintype ι] (s : ι → Fin N → R) : RepCochainComplex R (GA K N) :=
  kos.obj (Kos.of (one.obj (chart p N g η)) fun x : ι × Fin N => one.map (chartT p N g η x.1 x.2 - s x.1 x.2 • 𝟙 _))

variable {N}

def esym (x : Fin N → R) (i : Fin N) : R := ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), ∏ k ∈ I, x k

def disc [Fintype ι] (x : ι → Fin N → R) : R := ∏ j, ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (x j i.1 - x j i.2)

end ArtinAllFields.EF.Sh
