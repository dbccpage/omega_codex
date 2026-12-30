import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.AgreementAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ApproximantValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.OccurrencePointExtension₂
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c}

theorem pt_ext {T : Type} [CommRing T] (W : Over b T) {L : Type} [CommRing L] (z z' : W.Z →+* L)
    (hB : z.comp (algebraMap (WeightIwasawaAlgebra D b.c') W.Z) = z'.comp (algebraMap (WeightIwasawaAlgebra D b.c') W.Z))
    (hT : z.comp W.ρ = z'.comp W.ρ) : z = z' := by
  let S : Subalgebra (WeightIwasawaAlgebra D b.c') W.Z :=
    { (RingHom.eqLocus z z').toSubsemiring with
      algebraMap_mem' := fun a => RingHom.congr_fun hB a }
  have hle : Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range W.ρ) ≤ S :=
    Algebra.adjoin_le (by rintro _ ⟨t, rfl⟩; exact RingHom.congr_fun hT t)
  refine RingHom.ext fun a => ?_
  have ha : a ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range W.ρ) := by
    rw [W.gen]; exact Algebra.mem_top
  exact hle ha

theorem occurs_of_hidaFamily_ring_point {H : Type} (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h61 : OccurringPointsClosed) (h64 : SimplePointIdealCorollary) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c')
    (hf : b.IsTo f) {n : ℕ} (W : Over b (AbstractLevelHeckeAlgebra D c n)) (hW : IsHida C.loci n W) (z : W.Z →+* Ql B.p) :
    C.OccursInDegree D.β ((z.comp W.ρ).comp (prT D c n)) := by
  have hinj : Function.Injective (algebraMap W.Z W.bar) := by
    intro a a' h
    exact IsFractionRing.injective W.Z (FractionRing W.Z) (congrArg Subtype.val h)
  obtain ⟨z', hz'⟩ := ArtinGaloisProofs.F11_one.exists_lift (R := W.bar) hinj z
  have h := ArtinGaloisProofs.PointUniqueness.occurs_of_hidaFamily_point C hC h61 h64 f hf W hW z'
  have e : z'.comp W.bT = z.comp W.ρ := by
    rw [Over.bT, ← RingHom.comp_assoc, hz']
  rw [e] at h
  exact h

end ArtinGaloisProofs.OccurrencePointExtension₂
