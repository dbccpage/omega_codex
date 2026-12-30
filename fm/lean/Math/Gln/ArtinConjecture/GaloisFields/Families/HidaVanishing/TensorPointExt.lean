import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.Bases.UnobstructedEtaleLocus
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.UniquenessThroughGoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.LyingOver
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckePointLift
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec ArtinGaloisProofs.AnchorFamilyExistence
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def limitFamilyBase (b : FiniteOrderDiamondBase D c) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c') (hf : b.IsTo f) (l : bS D c →+* WeightDiamondIwasawaAlgebra D c)
    (hl : ∀ s x, IsLimS D c s x ↔ l s = x) : Bse D c where
  A := WeightIwasawaAlgebra D b.c'
  s := f.comp l
  kind := Or.inr ⟨b, RingEquiv.refl _, f, hf, Or.inl fun x z h => by
    show f (l x) = f z
    rw [(hl x z).1 h]⟩

theorem T_ext (b : Bse D c) {K : Type} [CommRing K] (φ ψ : b.T →+* K)
    (ha : ∀ a, φ (algebraMap b.A b.T a) = ψ (algebraMap b.A b.T a)) (ht : ∀ t, φ (b.incl t) = ψ (b.incl t)) :
    φ = ψ := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    have e : (a ⊗ₜ[bS D c] t : b.T) = algebraMap b.A b.T a * b.incl t := by
      show _ = (a ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : b.A) ⊗ₜ[bS D c] t)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e, map_mul, map_mul, ha, ht]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end ArtinGaloisProofs.HeckePointLift
