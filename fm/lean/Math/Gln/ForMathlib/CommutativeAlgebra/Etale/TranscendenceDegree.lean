import Gln.ForMathlib.Compatibility02.Lemmas

namespace Algebra

theorem isAlgebraic_of_formallyUnramified (D S : Type*) [CommRing D] [IsDomain D] [CommRing S]
    [IsDomain S] [Algebra D S] [FaithfulSMul D S] [FormallyUnramified D S] [EssFiniteType D S] :
    Algebra.IsAlgebraic D S := by
  let := FractionRing.liftAlgebra D (FractionRing S)
  have : FormallyUnramified (FractionRing D) (FractionRing S) := .of_restrictScalars D _ _
  have : EssFiniteType (FractionRing D) (FractionRing S) := .of_comp D _ _
  have separable := FormallyUnramified.isSeparable (FractionRing D) (FractionRing S)
  have : Algebra.IsAlgebraic D (FractionRing S) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing D)).mpr separable.isAlgebraic
  exact .of_injective (IsScalarTower.toAlgHom D S (FractionRing S)) (IsFractionRing.injective _ _)

theorem trdeg_eq_of_isAlgebraic.{u} (F : Type*) (R S : Type u) [CommRing F] [CommRing R]
    [CommRing S] [IsDomain S] [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
    [FaithfulSMul F R] [FaithfulSMul R S] [Algebra.IsAlgebraic R S] : trdeg F S = trdeg F R := by
  have : Nontrivial F := (algebraMap F S).domain_nontrivial
  rw [← trdeg_add_eq F R (A := S), trdeg_eq_zero (R := R) (A := S), add_zero]

theorem trdeg_eq_of_isFractionRing.{u} (R : Type*) (S K : Type u) [CommRing R] [CommRing S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] [FaithfulSMul R S]
    [IsFractionRing S K] : trdeg R S = trdeg R K :=
  have : Nontrivial S := (algebraMap S K).domain_nontrivial
  have : Algebra.IsAlgebraic S K := IsLocalization.isAlgebraic K (nonZeroDivisors S)
  (trdeg_eq_of_isAlgebraic R S K).symm

end Algebra
