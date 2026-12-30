import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.FractionFieldAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace TranscendenceDegreeCharP

theorem trdeg_eq_of_alg (k S A : Type) [Field k] [CommRing S] [IsDomain S] [Field A] [Algebra k S]
    [Algebra k A] [Algebra S A] [IsScalarTower k S A] [FaithfulSMul S A]
    [Algebra.IsAlgebraic S A] : Algebra.trdeg k S = Algebra.trdeg k A := by
  have h := trdeg_add_eq k S (A := A)
  have h0 : Algebra.trdeg S A = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h

theorem charP_K {p : ℕ} {F : Type} [Field F] [CharP F p] (R : Subring F) :
    CharP (FractionRing R) p :=
  charP_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R)) p

theorem charP_algebraicClosure_fractionRing {p : ℕ} {F : Type} [Field F] [CharP F p] (R : Subring F) :
    CharP (AlgebraicClosure (FractionRing R)) p := by
  haveI := charP_K (p := p) R
  exact charP_of_injective_algebraMap
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective p

theorem trdeg_R {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p] (R : Subring F) :
    (letI := ZMod.algebra R p; Algebra.trdeg (ZMod p) R) =
      (letI := charP_algebraicClosure_fractionRing (p := p) R; letI := ZMod.algebra (AlgebraicClosure (FractionRing R)) p;
        Algebra.trdeg (ZMod p) (AlgebraicClosure (FractionRing R))) := by
  letI iR : Algebra (ZMod p) R := ZMod.algebra R p
  have key : Algebra.trdeg (ZMod p) R = Algebra.trdeg (ZMod p) (AlgebraicClosure (FractionRing R)) := by
    haveI : IsScalarTower (ZMod p) R (AlgebraicClosure (FractionRing R)) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)
    haveI : FaithfulSMul R (AlgebraicClosure (FractionRing R)) := by
      rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R (FractionRing R)]
      exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)
    haveI : Algebra.IsAlgebraic R (FractionRing R) :=
      IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
    haveI : Algebra.IsAlgebraic R (AlgebraicClosure (FractionRing R)) :=
      Algebra.IsAlgebraic.trans R (FractionRing R) _
    exact trdeg_eq_of_alg (ZMod p) R (AlgebraicClosure (FractionRing R))
  convert key using 2
  exact Subsingleton.elim _ _

end TranscendenceDegreeCharP
end G
end PadicSections
