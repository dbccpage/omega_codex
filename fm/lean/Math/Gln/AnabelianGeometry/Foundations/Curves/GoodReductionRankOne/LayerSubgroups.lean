import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerStatements

noncomputable section

namespace PadicSections
namespace G

open B

section Vocab

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

def grdOneD (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) where
  carrier := {σ | ∀ y, σ y ∈ W ↔ y ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have := hσ (σ⁻¹ y)
    rw [show σ (σ⁻¹ y) = y from AlgEquiv.apply_symm_apply σ y] at this
    exact this.symm

def grdOneI (W : ValuationSubring (twT k₁ L A l (Set.range S))) : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  {σ | σ ∈ grdOneD W ∧ ∀ y ∈ W, W.valuation (σ y - y) < 1}

def grdOneH (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  IntermediateField.fixingSubgroup N

def grdOneH0 (N : IntermediateField L (twT k₁ L A l (Set.range S))) : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) :=
  (Subgroup.closure ({x | ∃ h ∈ grdOneH N, x = h ^ l} ∪
      {x | ∃ a ∈ grdOneH N, ∃ b ∈ grdOneH N, x = a * b * a⁻¹ * b⁻¹} ∪
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W})).topologicalClosure

def isNonconstantReductionOver {F : Type} [Field F] (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F) :
    Prop :=
  ∃ h : valuationLiesOverAlong ι O w, ¬ Function.Surjective (grdOneResHom ι O w h)

end Vocab

def InertiaTrivialOverReduction : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) →
    ∀ σ ∈ grdOneH N, σ ∈ grdOneI W → σ = 1

def DecompositionEqInertiaOffReductions : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
    (∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
      ¬ isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom)) →
    ∀ σ ∈ grdOneD W, σ ∈ grdOneI W

def ReductionRestrictsToReduction : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N' → N ≤ N' →
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) →
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom)

def ReductionGenusMonotone : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N N' : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N' → N ≤ N' → ∀ g₁ g₂ : ℤ,
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) g₁ →
    grdOneGood (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) g₂ → g₁ ≤ g₂

def DecompositionImageCardLe : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gW : ℤ,
    grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW →
    (grdOneH0 (l := l) N).relIndex ((grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N) ≤ l ^ (2 * gW.toNat)

def DecompositionGeneratedSubgroupCompl : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ H1 : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), H1 = grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N →
  ∀ σ ∈ grdOneH N, σ ∉ H1 → ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
    ∃ y ∈ IntermediateField.fixedField H1, ¬ (σ y ∈ W ↔ y ∈ W)

def GoodReductionGeneraSumEq : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    (∃ (m : ℕ) (w : Fin m → ValuationSubring N) (gs : Fin m → ℤ), Function.Injective w ∧
      (∀ i, 1 ≤ gs i ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (w i) (gs i)) ∧
      (∀ (v : ValuationSubring N) (gv : ℤ), 1 ≤ gv → grdOneGood (grdOneIota (k₁ := k₁) N) O v gv →
        ∃ i, w i = v) ∧
      ∑ i, gs i = gN) ∧
    (∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W → ∀ gW : ℤ,
      grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW →
      (grdOneH0 (l := l) N).relIndex ((grdOneD W ⊓ grdOneH N) ⊔ grdOneH0 (l := l) N) = l ^ (2 * gW.toNat)) ∧
    grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N = grdOneH N

end G
end PadicSections
