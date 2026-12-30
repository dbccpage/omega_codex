import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

def algEquivToConstAut (σ : N ≃ₐ[k] N) : ConstantPreservingAut₃ k N :=
  ⟨σ.toRingEquiv, fun c => ⟨c, σ.commutes c⟩, fun c => ⟨c, by simp⟩⟩

open Classical in
def valueAtPlace (V : HPlace k N) (f : N) : k :=
  if h : ∃ a : k, V.1.valuation (f - algebraMap k N a) < 1 then h.choose else 0

def cuspDivisor (Cu : Finset (HPlace k N)) (e : ℕ) : HDiv k N := ∑ x ∈ Cu, Finsupp.single x (e : ℤ)

def cuspRiemannRochSpace (Cu : Finset (HPlace k N)) (e : ℕ) : Submodule k N := LSp (cuspDivisor Cu e)

variable (Cu T : Finset (HPlace k N)) (e : ℕ)

def placeValueVector (o : Fin T.card ≃ T) (f : N) : Fin T.card → k := fun j => valueAtPlace (o j).1 f

def valueVectorPivots (o : Fin T.card ≃ T) : Set (Fin T.card) :=
  {j | ∃ f ∈ cuspRiemannRochSpace Cu e, placeValueVector T o f j ≠ 0 ∧ ∀ j' < j, placeValueVector T o f j' = 0}

def isEchelonElement (o : Fin T.card ≃ T) (j : Fin T.card) (f : N) : Prop :=
  f ∈ cuspRiemannRochSpace Cu e ∧ ∀ j' ∈ valueVectorPivots Cu T e o, placeValueVector T o f j' = if j = j' then 1 else 0

open Classical in
def echelonElement (o : Fin T.card ≃ T) (j : Fin T.card) : N :=
  if h : j ∈ valueVectorPivots Cu T e o ∧ ∃ f, isEchelonElement Cu T e o j f then h.2.choose else 0

open Classical in
def paddedEchelonElement {B : ℕ} (o : Fin T.card ≃ T) (i : Fin B) : N :=
  if h : (i : ℕ) < T.card then echelonElement Cu T e o ⟨i, h⟩ else 0

abbrev frameNormalFormIndex (B : ℕ) (Q : Type) : Type := (Fin B × Fin B) ⊕ (Q × Fin B × Fin B)

variable {Q : Type} [Group Q] [Fintype Q] (ρ : Q →* (N ≃ₐ[k] N))

open Classical in
def frameNormalForm (B : ℕ) (o : Fin T.card ≃ T) (q0 : Q) : frameNormalFormIndex B Q → k
  | Sum.inl (i, i') => if h : (i : ℕ) < T.card ∧ (i' : ℕ) < T.card then
      (if (⟨i, h.1⟩ : Fin T.card) ∈ valueVectorPivots Cu T e o then
        placeValueVector T o (echelonElement Cu T e o ⟨i, h.1⟩) ⟨i', h.2⟩ else 0) else 0
  | Sum.inr (q, i, i') => if h : (i : ℕ) < T.card ∧ (i' : ℕ) < T.card then
      (if HPlace.push (algEquivToConstAut (ρ (q0 * q * q0⁻¹))) (o ⟨i, h.1⟩).1 = (o ⟨i', h.2⟩).1 then 1 else 0) else 0

open Classical in
def frameChowForm (B : ℕ) : MvPolynomial (Option (frameNormalFormIndex B Q)) k :=
  ∏ fr : (Fin T.card ≃ T) × Q, (MvPolynomial.X none -
    ∑ x, MvPolynomial.C (frameNormalForm Cu T e ρ B fr.1 fr.2 x) * MvPolynomial.X (some x))

open Classical in
def frameAveragedElement (B : ℕ) (mu : MvPolynomial (frameNormalFormIndex B Q) k) (i : Fin B) : N :=
  ∑ fr : (Fin T.card ≃ T) × Q,
    algebraMap k N (MvPolynomial.eval (frameNormalForm Cu T e ρ B fr.1 fr.2) mu) * paddedEchelonElement Cu T e fr.1 i

def largeDegreeAndPoints (gN : ℕ) : Prop := 2 * gN + 1 ≤ e * Cu.card ∧ 2 * (e * Cu.card) ^ 3 < T.card

end MarkedCurveModel
end G
end PadicSections
