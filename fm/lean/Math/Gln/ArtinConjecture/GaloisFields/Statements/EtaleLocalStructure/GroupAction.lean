import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)
def GaloisActsOnHeckeAlgebra : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B),
  (∀ g g' : AbsGaloisRat, GalK D g → GalK D g' → ∀ t t'' : bT D c, ActRel (g * g') t t'' ↔ ∃ t', ActRel g' t t' ∧ ActRel g t' t'') ∧
  (∀ (g : AbsGaloisRat) (t : bT D c), GalK D g → ∃ t', ActRel g t t') ∧
  ∃ G0 : Finset AbsGaloisRat, (∀ g ∈ G0, GalK D g) ∧ ∀ g, GalK D g → ∃ g0 ∈ G0, ∀ t t' : bT D c, ActRel g t t' ↔ ActRel g0 t t'
def IdempotentOfGaloisAction : Prop := GaloisActsOnHeckeAlgebra → PatternMatrixRingHom → ExistsIdempotentChainMap
end ArtinGalois.Fam
