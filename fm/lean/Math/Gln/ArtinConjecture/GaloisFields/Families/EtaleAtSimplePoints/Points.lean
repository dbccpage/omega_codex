import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.UnobstructedExtension
import Gln.ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.GenericFibre
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63v
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

theorem pt_comp (b : Bse D c) {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (r : b.X C →+* L) :
    b.pt C (ι.comp r) = ι.comp (b.pt C r) := rfl

theorem incl_levelwiseAlgebraMap_eq (b : Bse D c) (s : bS D c) : b.incl (levelwiseAlgebraMap D c s) = algebraMap b.A b.T (b.s s) := by
  show (1 : b.A) ⊗ₜ[bS D c] (algebraMap (bS D c) (bT D c) s) = _
  rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

theorem mk_incl_levelwiseAlgebraMap_eq (b : Bse D c) (s : bS D c) :
    Ideal.Quotient.mk (b.OccurringPointsIdeal C) (b.incl (levelwiseAlgebraMap D c s)) = algebraMap b.A (b.X C) (b.s s) := by
  rw [incl_levelwiseAlgebraMap_eq]; rfl

theorem X_reduced (b : Bse D c) : IsReduced (b.X C) := by
  refine (Ideal.isRadical_iff_quotient_reduced _).1 (radical_sInf _ ?_)
  rintro P ⟨L, _, y, rfl, -⟩
  exact RingHom.ker_isPrime y

end ArtinGaloisProofs.f6_63v
