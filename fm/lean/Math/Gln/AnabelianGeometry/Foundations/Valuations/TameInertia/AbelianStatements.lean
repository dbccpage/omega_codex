import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

def AbFr : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F →
  ∃ (g : X.G) (n : ℕ), 1 ≤ n ∧ ∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ n

def AbelianTameInertiaProperty : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ X : Cv K, FiniteDimensional K X.F → X.S.Finite →
  ∀ (L : Type) (_ : Field L) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L (HE.Cl K)) (S : Set (HPlace (kF (K := K) p) L))
    (rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)),
  (∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K)) →
  (algebraMap L (HE.Cl K)).fieldRange = Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) → IsFunField (kF (K := K) p) L →
  Algebra.IsAlgebraic L (HE.Cl K) → S.Finite → (∀ (w : ValuationSubring (HE.Cl K)) (V : HPlace (kF (K := K) p) L),
    w.comap (algebraMap L (HE.Cl K)) = V.1 → (V ∈ S ↔ ¬ Gd X.F X.S w)) → (∀ g t, ((rs g t : twT _ L (HE.Cl K) l S) : HE.Cl K) = g.1 t) →
  ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) → U ≤ X.G → GeometricProLKernelSet p l X ⊆ U →
    IsOpen {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S | ∃ g : X.G, g.1 ∈ U ∧ ∀ t, rs g t = σ t}

def AbInv : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (L : Type) (_ : Field L) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L (HE.Cl K))
    (S : Set (HPlace (kF (K := K) p) L)) (Q : ℕ) (ph : twT (kF (K := K) p) L (HE.Cl K) l S ≃+* twT (kF (K := K) p) L (HE.Cl K) l S)
    (C : Subgroup (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)),
  (∀ c : kF (K := K) p, algebraMap L (HE.Cl K) (algebraMap _ L c) = (c : HE.Cl K)) → IsFunField (kF (K := K) p) L →
  Algebra.IsAlgebraic L (HE.Cl K) → S.Finite → twFrob Q ph → IsClosed (C : Set (towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S)) →
  (∀ g g' : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, twIsConj ph g g' → g⁻¹ * g' ∈ C) → (∀ g h : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, g * h * g⁻¹ * h⁻¹ ∈ C) →
  ∃ e : ℕ, ∀ g : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S, g ^ l ^ e ∈ C

def TaU : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ), Y.IsAdmissibleCurve p a → ∃ (a₀ : ℕ) (u : HE.Cl K), 1 ≤ a₀ ∧
  u ∈ SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a₀ ∧ u ≠ 0 ∧ (∀ w, Gd Y.F Y.S w → w.valuation u = 1) ∧
  ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ¬ Gd Y.F Y.S w → w.valuation u ≠ 1

def TaK : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a a' e : ℕ) (u f : HE.Cl K), Y.IsAdmissibleCurve p a → 1 ≤ a' → l ^ e ∣ p ^ a' - 1 →
  u ∈ SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a' → u ≠ 0 → (∀ w, Gd Y.F Y.S w → w.valuation u = 1) → f ^ l ^ e = u → ∀ g ∈ GeometricProLKernelSet p l Y, g f = f

def TaI : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (Y : Cv K) (a : ℕ) (i : Y.G) (w : ValuationSubring (HE.Cl K)) (u : HE.Cl K), Y.IsAdmissibleCurve p a →
  i.1 ∉ GeometricProLKernelSet p l Y → HE.InertAt i.1 w → w ≠ ⊤ → (∃ a' : ℕ, 1 ≤ a' ∧ u ∈ SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a') → u ≠ 0 → w.valuation u ≠ 1 →
  ∃ e₀ : ℕ, ∀ e, e₀ ≤ e → ∀ f : HE.Cl K, f ^ l ^ e = u → i.1 f ≠ f

end AffineCurveCorrespondences
end G
end PadicSections
