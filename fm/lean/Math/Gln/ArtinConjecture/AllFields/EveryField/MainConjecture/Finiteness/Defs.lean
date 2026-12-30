import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt IsLocPt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (O : Type) {Λ C : Type} [CommRing O] [CommRing Λ] [Algebra O Λ] [CommRing C] (b : Gal.Frame F) (S : F.Lev)

structure IsUniv (P : GPt F n Λ) : Prop where
  loc : IsLocalHom (algebraMap O Λ)
  pt : IsLocPt b S P
  lift : ∀ (C : Type) [CommRing C] [IsCNL C] [Algebra O C] [IsLocalHom (algebraMap O C)] (Q : GPt F n C), IsLocPt b S Q →
    ∃! z : Λ →ₐ[O] C, IsLocalHom z ∧ P.map z = Q

def diagPt (χ : Fin (n + 1) → F.G → C) : GPt F n C := { b.o n C with x := fun g => ⟨.diagonal (χ · g), 0⟩ }

end ArtinAllFields.EF.MC.TupleFiniteness
