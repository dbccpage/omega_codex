import Gln.ArtinConjecture.GaloisFields.Families.ExtendedLimit.LevelData
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial Topology
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnramifiedIwasawaPoints
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints

theorem yn_aeval [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T]
    (W : Over b T) (yb : W.bar →+* Ql B.p) (t : W.Z) (p : (WeightIwasawaAlgebra D b.c')[X]) :
    yb (algebraMap W.Z W.bar (aeval t p)) = p.eval₂ (yb.comp W.bB) (yb (algebraMap W.Z W.bar t)) := by
  rw [aeval_def]
  exact Polynomial.hom_eval₂ p (algebraMap (WeightIwasawaAlgebra D b.c') W.Z) (yb.comp (algebraMap W.Z W.bar)) t

theorem y_eval [CanP] {B : Base} {D : Datum B} {c : Coef B} {b : FiniteOrderDiamondBase D c} {T : Type} [CommRing T]
    (W : Over b T) (yb : W.bar →+* Ql B.p) (t : W.bar) (p : (WeightIwasawaAlgebra D b.c')[X]) :
    yb (p.eval₂ W.bB t) = p.eval₂ (yb.comp W.bB) (yb t) :=
  Polynomial.hom_eval₂ p W.bB yb t

theorem homog {K : Type} [CommRing K] (d : ℕ) (c : ℕ → K) (U F : K)
    (h : F ^ d + ∑ i ∈ Finset.range d, c i * F ^ i = 0) :
    (U * F) ^ d + ∑ i ∈ Finset.range d, c i * (U * F) ^ i * U ^ (d - i) = 0 := by
  have e := congrArg (U ^ d * ·) h
  simp only [mul_zero, mul_add, Finset.mul_sum] at e
  rw [← e, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := (Finset.mem_range.1 hi).le
  conv_rhs => rw [show d = i + (d - i) by omega, pow_add]
  ring

variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {b : FiniteOrderDiamondBase D c} {Z : Over b 𝓕.A} {Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)}

def uE (Z : Over b 𝓕.A) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X]) : Z.ext (oW b.c') :=
  Z.eL _ ((derivative P).eval₂ Z.bB (Z.bT (𝓕.π s)))

def rq (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c'))
    (s : bT D c) (i : ℕ) : ArtinSoluble.Iwasawa b.c'.WW (WeightGroup D) :=
  lim hIw hO hS b.c' fun n => (qn Zn f s n).coeff i

def limitCoefficient (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n)) (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c'))
    (s : bT D c) (i : ℕ) : ArtinSoluble.Iwasawa b.c'.WW (WeightGroup D) :=
  lim hIw hO hS b.c' fun n => (Qn Zn f s n).coeff i

def hE (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (Z : Over b 𝓕.A) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n))
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X]) : Z.ext (oW b.c') :=
  ∑ i ∈ Finset.range P.natDegree, Z.eR _ (rq hIw hO hS Zn f s i) * Z.eL _ (Z.bT (𝓕.π s)) ^ i

def HmE (hIw : PIw) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (Z : Over b 𝓕.A) (Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n))
    (f : ∀ n, (Zn n).ext (integersToCompletedUnramified b.c')) (s : bT D c) (P : (WeightIwasawaAlgebra D b.c')[X]) : Z.ext (oW b.c') :=
  hE hIw hO hS Z Zn f s P ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
    Z.eR _ (limitCoefficient hIw hO hS Zn f s i) * hE hIw hO hS Z Zn f s P ^ i * uE Z s P ^ (P.natDegree - i)

end ArtinGaloisProofs.UnramifiedIwasawaPoints
