import Gln.AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def Br : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite → ∃ (L : Type) (_ : Field L) (_ : Algebra (kF (K := K) p) L)
  (_ : Algebra L (HE.Cl K)) (S : Set (HPlace (kF (K := K) p) L)) (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)),
  (∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K)) ∧
  (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ∧ IsFunField (kF (K := K) p) L ∧
  Algebra.IsAlgebraic L (HE.Cl K) ∧ S.Finite ∧ (∀ (w : ValuationSubring (HE.Cl K)) (V : HPlace (kF (K := K) p) L),
    w.comap (algebraMap L (HE.Cl K)) = V.1 → (V ∈ S ↔ ¬ Gd X.F X.S w)) ∧ (∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) ∧
  (∀ g : X.G, rs g = 1 ↔ g.1 ∈ GeometricProLKernelSet p l X) ∧ (∀ σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, ∃ g, ∀ t, rs g t = σ t) ∧
  (∀ (g : X.G) (n : ℕ), 1 ≤ n → (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ n) → twFrob (p ^ n) (rs g)) ∧
  ∀ a : ℕ, X.IsAdmissibleCurve p a → twHypS S ∧ (∃ g : X.G, ∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ a) ∧ ∀ dg g₀, AreDegreesAndFrobeniusElements p X a dg g₀ → ∀ (g : X.G) (n : ℕ) (v : X.I), 1 ≤ n →
    (∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ (a * n)) → {V : HPlace (kF (K := K) p) L | CurveTraceFormula.phFix (rs g) V ∧ ∃ w : ValuationSubring (HE.Cl K),
      w.comap (algebraMap L (HE.Cl K)) = V.1 ∧ w.comap (algebraMap X.F (HE.Cl K)) = v.1}.ncard = if dg v ∣ n then dg v else 0
def yy (p : ℕ) [Fact p.Prime] : HE.Cl (RatFunc (ZMod p)) := algebraMap (RatFunc (ZMod p)) _ RatFunc.X
def RationalTripodCurve (p : ℕ) [Fact p.Prime] : Cv (RatFunc (ZMod p)) := ⟨⊥, {v | ∃ w : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
  w.comap (algebraMap (⊥ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))) _) = v ∧ ¬ (w.valuation (yy p) = 1 ∧ w.valuation (yy p - 1) = 1)}⟩
def CommonClosureCase : Prop := ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ (X : Cv (RatFunc (ZMod p))) C, FiniteDimensional (RatFunc (ZMod p)) X.F → X.S.Finite →
  Cor p l X (RationalTripodCurve p) C → ∃ pi : HE.Cl (RatFunc (ZMod p)) →+* HE.Cl (RatFunc (ZMod p)), ∀ q ∈ C, ∀ t, (∀ g ∈ GeometricProLKernelSet p l (RationalTripodCurve p), g t = t) → pi (q.2 t) = q.1 (pi t)
def RedOf : Prop := Br → CommonClosureCase → TripodMainTheorem



end AffineCurveCorrespondences
end G
end PadicSections
