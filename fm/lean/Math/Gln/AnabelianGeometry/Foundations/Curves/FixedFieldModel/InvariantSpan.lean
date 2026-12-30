import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.EchelonBasis
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.TorsionDivisors

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N] {Q : Type} [Group Q] [Fintype Q]

open Classical in
def injPaddedEchelonElement (Cu T : Finset (HPlace k N)) (e : ℕ) {B : ℕ} (o : Fin T.card ≃ T) (i : Fin B) : N :=
  if Set.InjOn (placeValueVector T o) (cuspRiemannRochSpace Cu e : Set N) then paddedEchelonElement Cu T e o i else 0

open Classical in
def intFrameAveragedElement (Cu T : Finset (HPlace k N)) (e : ℕ) (ρ : Q →* (N ≃ₐ[k] N)) (B : ℕ)
    (mu : MvPolynomial (frameNormalFormIndex B Q) ℤ) (i : Fin B) : N :=
  ∑ fr : (Fin T.card ≃ T) × Q,
    algebraMap k N (MvPolynomial.eval₂ (Int.castRingHom k) (frameNormalForm Cu T e ρ B fr.1 fr.2) mu) *
      injPaddedEchelonElement Cu T e fr.1 i

def IsCurveActionWithPointSets (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN : ℕ) : Prop :=
  IsAlgClosed k ∧ IsFunField k N ∧ IsGenus k N (gN : ℤ) ∧ Function.Injective ρ ∧
    (∀ x ∈ Cu, x.deg = 1) ∧ (∀ V ∈ T, V.deg = 1) ∧ Disjoint Cu T ∧
    (∀ q V, V ∈ Cu ↔ HPlace.push (algEquivToConstAut (ρ q)) V ∈ Cu) ∧ (∀ q V, V ∈ T ↔ HPlace.push (algEquivToConstAut (ρ q)) V ∈ T)

def invariantRiemannRochSpace (ρ : Q →* (N ≃ₐ[k] N)) (Cu : Finset (HPlace k N)) (e : ℕ) : Submodule k N where
  carrier := {w | w ∈ cuspRiemannRochSpace Cu e ∧ ∀ q, ρ q w = w}
  add_mem' := fun ha hb => ⟨(cuspRiemannRochSpace Cu e).add_mem ha.1 hb.1, fun q => by rw [map_add, ha.2 q, hb.2 q]⟩
  zero_mem' := ⟨(cuspRiemannRochSpace Cu e).zero_mem, fun q => map_zero _⟩
  smul_mem' := fun c w hw => ⟨(cuspRiemannRochSpace Cu e).smul_mem c hw.1, fun q => by rw [map_smul, hw.2 q]⟩

def IsInnerRigidAction (ρ : Q →* (N ≃ₐ[k] N)) : Prop :=
  ∀ σ : N ≃ₐ[k] N, (∀ q, ∃ q', σ * ρ q * σ⁻¹ = ρ q') → (∃ q₀, ∀ q, σ * ρ q * σ⁻¹ = ρ (q₀ * q * q₀⁻¹)) →
    σ ∈ ρ.range

def EchelonBasisRiemannRoch : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e : ℕ), IsCurveActionWithPointSets ρ Cu T gN → largeDegreeAndPoints Cu T e gN →
    (∀ o : Fin T.card ≃ T, LinearIndependent k (fun j : valueVectorPivots Cu T e o => echelonElement Cu T e o j) ∧
      Submodule.span k (Set.range fun j : valueVectorPivots Cu T e o => echelonElement Cu T e o j) = cuspRiemannRochSpace Cu e)

def AveragesSpanInvariants : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e : ℕ), IsCurveActionWithPointSets ρ Cu T gN → largeDegreeAndPoints Cu T e gN →
    IsInnerRigidAction ρ → (Fintype.card Q : k) ≠ 0 → ∀ B : ℕ, T.card ≤ B →
    Submodule.span k {w | ∃ (mu : MvPolynomial (frameNormalFormIndex B Q) ℤ) (i : Fin B), w = intFrameAveragedElement Cu T e ρ B mu i} = invariantRiemannRochSpace ρ Cu e

def InvariantsGenerateFixedField : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e gL : ℕ), IsCurveActionWithPointSets ρ Cu T gN → Cu.Nonempty →
    IsGenus k (IntermediateField.fixedField ρ.range) (gL : ℤ) → (4 * gL + 2) * Fintype.card Q ≤ e →
    IntermediateField.adjoin k (invariantRiemannRochSpace ρ Cu e : Set N) = IntermediateField.fixedField ρ.range ∧
      ∀ x ∈ Cu, ∃ w ∈ invariantRiemannRochSpace ρ Cu e, w ∉ x.1

def AveragesAreInvariant : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e : ℕ), IsCurveActionWithPointSets ρ Cu T gN →
    ∀ (B : ℕ), T.card ≤ B → ∀ (mu : MvPolynomial (frameNormalFormIndex B Q) ℤ) (i : Fin B),
      intFrameAveragedElement Cu T e ρ B mu i ∈ cuspRiemannRochSpace Cu e ∧ ∀ q : Q, ρ q (intFrameAveragedElement Cu T e ρ B mu i) = intFrameAveragedElement Cu T e ρ B mu i

open Classical in
def FixedPoleBoundMemRiemannRoch : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e e₀ : ℕ), IsCurveActionWithPointSets ρ Cu T gN →
    e₀ * Fintype.card Q ≤ e → ∀ (DL : HDiv k (IntermediateField.fixedField ρ.range)),
    (∀ y, DL y = if ∃ x ∈ Cu, x.1.comap (algebraMap (IntermediateField.fixedField ρ.range) N) = y.1
      then (e₀ : ℤ) else 0) →
    ∀ f ∈ LSp DL, ((f : IntermediateField.fixedField ρ.range) : N) ∈ cuspRiemannRochSpace Cu e

def rationalInvariantRiemannRoch (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (e : ℕ) (k₁ : Subfield k) : Set N :=
  {w | w ∈ cuspRiemannRochSpace Cu e ∧ (∀ q, ρ q w = w) ∧ ∀ V ∈ T, valueAtPlace V w ∈ k₁}

def AveragesSpanRationalInvariants : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e : ℕ), IsCurveActionWithPointSets ρ Cu T gN → largeDegreeAndPoints Cu T e gN →
    IsInnerRigidAction ρ → (Fintype.card Q : k) ≠ 0 → ∀ (B : ℕ), T.card ≤ B → ∀ k₁ : Subfield k,
    (∀ o q₀ x, frameNormalForm Cu T e ρ B o q₀ x ∈ k₁) →
    (∀ mu i, intFrameAveragedElement Cu T e ρ B mu i ∈ rationalInvariantRiemannRoch ρ Cu T e k₁) ∧
    ∀ w ∈ rationalInvariantRiemannRoch ρ Cu T e k₁, ∃ (s : Finset (MvPolynomial (frameNormalFormIndex B Q) ℤ × Fin B)) (cc : _ → k),
      (∀ x, cc x ∈ k₁) ∧ w = ∑ x ∈ s, algebraMap k N (cc x) * intFrameAveragedElement Cu T e ρ B x.1 x.2

def FixedFieldModelSemilinearStable : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (gN e : ℕ), IsCurveActionWithPointSets ρ Cu T gN → largeDegreeAndPoints Cu T e gN →
    IsInnerRigidAction ρ → (Fintype.card Q : k) ≠ 0 → ∀ (B : ℕ), T.card ≤ B → ∀ k₁ : Subfield k,
    (∀ a : k, IsAlgebraic k₁ a → a ∈ k₁) → (∀ o q₀ x, frameNormalForm Cu T e ρ B o q₀ x ∈ k₁) →
    let L₁ := Subfield.closure (Set.range (fun c : k₁ => algebraMap k N c) ∪
      {w | ∃ mu i, w = intFrameAveragedElement Cu T e ρ B mu i})
    (L₁ : Set N) ⊆ IntermediateField.fixedField ρ.range ∧
    IntermediateField.adjoin k (L₁ : Set N) = IntermediateField.fixedField ρ.range ∧
    (∀ a ∈ L₁, IsAlgebraic k a → ∃ c ∈ k₁, a = algebraMap k N c) ∧
    (∃ t ∈ L₁, Transcendental k t) ∧ (∀ x ∈ Cu, ∃ a ∈ L₁, a ∉ x.1) ∧
    ∀ (thK : k ≃+* k) (th : N ≃+* N), (∀ c, th (algebraMap k N c) = algebraMap k N (thK c)) →
      (∀ c, c ∈ k₁ ↔ thK c ∈ k₁) → (∀ V V', carriesPlace₃ th V V' → (V ∈ Cu ↔ V' ∈ Cu)) →
      (∀ V V', carriesPlace₃ th V V' → (V ∈ T ↔ V' ∈ T)) → (∀ q, ∃ q', ∀ x, th (ρ q x) = ρ q' (th x)) →
      ∀ a ∈ L₁, th a ∈ L₁

end MarkedCurveModel
end G
end PadicSections
