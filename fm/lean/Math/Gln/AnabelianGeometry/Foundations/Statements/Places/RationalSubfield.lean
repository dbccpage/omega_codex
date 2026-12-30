import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def FunctionFieldInRationalClosure : Prop := ∀ (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], IsFunField ka K →
  ∃ (e : HE.Cl K ≃+* HE.Cl (RatFunc (ZMod p))) (F : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) (c : HE.GK K →* HE.GK (RatFunc (ZMod p))),
    FiniteDimensional (RatFunc (ZMod p)) F ∧ (∀ z, z ∈ F ↔ ∃ x : K, e (algebraMap K (HE.Cl K) x) = z) ∧ (∀ g x, c g (e x) = e (g x)) ∧ c.range = F.fixingSubgroup ∧ Continuous c
def TowerInRationalClosure : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (K : Type) [Field K] (e : HE.Cl K ≃+* HE.Cl (RatFunc (ZMod p))), ∃ Θ : TT p l K →+* HE.Cl (RatFunc (ZMod p)),
  Θ (algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) = yy p ∧ (∀ c : kF (K := K) p, Θ (algebraMap (RatFunc (kF (K := K) p)) _ (RatFunc.C c)) = e (c : HE.Cl K)) ∧
  (∀ g : HE.GK (RatFunc (ZMod p)), (g ∈ GeometricProLKernelSet p l (RationalTripodCurve p) ↔ ∀ t, g (Θ t) = Θ t) ∧ ∃ σ : RingAut (TT p l K), ∀ t, Θ (σ t) = g (Θ t)) ∧
  ∀ σ : RingAut (TT p l K), σ (algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X) = algebraMap (RatFunc (kF (K := K) p)) _ RatFunc.X →
    ∃ g : HE.GK (RatFunc (ZMod p)), ∀ t, Θ (σ t) = g (Θ t)
def TripodIsCurve : Prop := ∀ (p : ℕ) [Fact p.Prime], IsFunField (ZMod p) (RatFunc (ZMod p)) ∧ (RationalTripodCurve p).IsAdmissibleCurve p 1 ∧ (RationalTripodCurve p).G = ⊤ ∧
  ∀ w, w ≠ ⊤ → (Gd (RationalTripodCurve p).F (RationalTripodCurve p).S w ↔ w.valuation (yy p) = 1 ∧ w.valuation (yy p - 1) = 1)
def TowerInRationalClosureReduction : Prop := Br → TripodIsCurve → TowerInRationalClosure
def RedOf2 : Prop := FunctionFieldInRationalClosure → TowerInRationalClosure → TripodIsCurve → CommonClosureCase → TripodMainTheorem

end AffineCurveCorrespondences
end G
end PadicSections
