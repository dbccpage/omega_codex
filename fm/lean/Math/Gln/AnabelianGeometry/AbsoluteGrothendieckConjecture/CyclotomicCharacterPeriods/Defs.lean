import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CyclotomicCharacterPeriods.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FontaineTheta.Main

namespace AbsoluteGrothendieck.CyclotomicCharacterPeriods
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.T1 Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

abbrev wittTiltIntegers : Type := WittVector p (TiltIntegers p)

abbrev cyclotomicWittRing : Type := AdjoinRoot (cyclotomic (p ^ (k + 1)) (wittTiltIntegers p))

def cyclotomicWittOf : wittTiltIntegers p →+* cyclotomicWittRing p k := AdjoinRoot.of _

def cyclotomicWittRoot : cyclotomicWittRing p k := AdjoinRoot.root _

def cyclotomicWittRootSubOne : cyclotomicWittRing p k := cyclotomicWittRoot p k - 1

def cyclotomicWittTeichmuller : TiltIntegers p →* cyclotomicWittRing p k :=
  (cyclotomicWittOf p k : wittTiltIntegers p →* cyclotomicWittRing p k).comp (WittVector.teichmuller p)

variable {p k} in
def cyclotomicWittLift {B : Type} [CommRing B] (f : wittTiltIntegers p →+* B) (x : B)
    (hx : (cyclotomic (p ^ (k + 1)) B).eval x = 0) : cyclotomicWittRing p k →+* B :=
  AdjoinRoot.lift f x (by rw [eval₂_eq_eval_map, map_cyclotomic]; exact hx)

theorem eval_cyclotomic_cyclotomicWittRoot : (cyclotomic (p ^ (k + 1)) (cyclotomicWittRing p k)).eval (cyclotomicWittRoot p k) = 0 := by
  have h := AdjoinRoot.eval₂_root (cyclotomic (p ^ (k + 1)) (wittTiltIntegers p))
  rwa [eval₂_eq_eval_map, map_cyclotomic] at h

def cyclotomicWittFrobenius : cyclotomicWittRing p k →+* cyclotomicWittRing p k :=
  cyclotomicWittLift ((cyclotomicWittOf p k).comp WittVector.frobenius) (cyclotomicWittRoot p k) (eval_cyclotomic_cyclotomicWittRoot p k)

def cyclotomicWittAction (σ : padicInertiaSubgroup p) : cyclotomicWittRing p k →+* cyclotomicWittRing p k :=
  cyclotomicWittLift ((cyclotomicWittOf p k).comp (WittVector.map (galoisHomTiltIntegers p σ))) (cyclotomicWittRoot p k) (eval_cyclotomic_cyclotomicWittRoot p k)

def fontaineThetaComplexPadic : wittTiltIntegers p →+* ℂ_[p] :=
  (unitBallSubring ℂ_[p]).subtype.comp (WittVector.fontaineTheta (unitBallSubring ℂ_[p]) p)

variable {p} in
def cyclotomicWittTheta (η : ℂ_[p]) (hη : IsPrimitiveRoot η (p ^ (k + 1))) : cyclotomicWittRing p k →+* ℂ_[p] :=
  cyclotomicWittLift (fontaineThetaComplexPadic p) η (hη.isRoot_cyclotomic (pow_pos hp.out.pos _))

def cyclotomicWittReduction : cyclotomicWittRing p k →+* TiltIntegers p :=
  cyclotomicWittLift WittVector.constantCoeff 1 (by
    rw [eval_one_cyclotomic_prime_pow]; exact CharP.cast_eq_zero _ p)

variable {p} in
def cyclotomicWittXi (α : TiltIntegers p) : cyclotomicWittRing p k := cyclotomicWittTeichmuller p k (α ^ (p - 1)) - cyclotomicWittRootSubOne p k

end
end AbsoluteGrothendieck.CyclotomicCharacterPeriods
