import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets IsAbelianProPQuotient₂ SmallV sqrtF I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum)
namespace ArtinGalois.BNodes23

def InertiaG : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (c : AbsGaloisRat) (Pv : Ideal Zb) (dW : ℕ)
  (aw : AbsGaloisRat → Fin dW → ℤ_[p]), d9.IsAdaptedConjugation c → SmallV d8 Pv → IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW aw →
  ∃ x ∈ Ine Pv ⊓ Gal (d2.k ⊔ d9.F ⊔ d6.M), aw x ≠ 0
def ConjugatesDistinctOfInertia : Prop := InertiaG → ArtinGalois.BNodes18.ConjDistinctW

end ArtinGalois.BNodes23
