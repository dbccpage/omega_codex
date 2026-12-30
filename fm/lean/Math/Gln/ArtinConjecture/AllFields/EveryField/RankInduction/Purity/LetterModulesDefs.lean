import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory
variable (R L : Type) [CommRing R]

abbrev Pol : Type := MonoidAlgebra R (FreeMonoid L)

structure GeometricPointModule where
  (k V : Type)
  [field : Field k] [closed : IsAlgClosed k] [char : CharZero k] [add : AddCommGroup V] [mod : Module k V] [fin : Module.Finite k V] [nt : Nontrivial V]
  g : R →+* k
  ρ : L → Module.End k V
attribute [instance] GeometricPointModule.field GeometricPointModule.closed GeometricPointModule.char GeometricPointModule.add GeometricPointModule.mod GeometricPointModule.fin GeometricPointModule.nt

variable {R L} {R' k B V : Type} [CommRing R'] [CommRing k] [Ring B] [Algebra k B] [AddCommGroup V] [Module k V]

def ev (g : R →+* k) (ρ : L → B) : Pol R L →+* B :=
  MonoidAlgebra.liftNCRingHom ((algebraMap k B).comp g) (FreeMonoid.lift ρ) fun _ _ => Algebra.commutes _ _
abbrev kerOf (g : R →+* k) (ρ : L → B) : Ideal (Pol R L) := RingHom.ker (ev g ρ)
abbrev centre (P : Ideal (Pol R L)) : Ideal R := P.comap (algebraMap R _)

def subst (d : L → L →₀ R) (g : R →+* k) (ρ : L → V) (l : L) : V := (d l).sum fun l' r => g r • ρ l'

namespace GeometricPointModule
variable (M : GeometricPointModule R L)
abbrev ker : Ideal (Pol R L) := kerOf M.g M.ρ
def Simple : Prop := Algebra.adjoin M.k (Set.range M.ρ) = ⊤
abbrev on (g : R' →+* M.k) (ρ : L → Module.End M.k M.V) : GeometricPointModule R' L := ⟨M.k, M.V, g, ρ⟩
end GeometricPointModule

def Sub (Y : ArtinAllFields.OperatorCalculus.Cx k) (op : L → (Y ⟶ Y)) (ρ : L → Module.End k V) : Prop :=
  ∃ (j : ℤ) (N : Submodule k (Y.homology j)) (π : Y.homology j →ₗ[k] V), N.map π = ⊤ ∧
    ∀ l, ∀ x ∈ N, (HomologicalComplex.homologyMap (op l) j).hom x ∈ N ∧ π ((HomologicalComplex.homologyMap (op l) j).hom x) = ρ l (π x)

end ArtinAllFields.EF.RankInduction₂.Purity₃
