import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationInjective.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def ReducedTowerCharacterCountLe : Prop :=
  CyclicQuotientCountsTransfer → UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), ∀ hW : TowerValuationLiesOver O W, IsGaloisStableTowerValuation W →
    letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
    letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
    ∀ Sb : Fin n → HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) g Sb →
      ∀ H : Subgroup (towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)), IsOpen (H : Set (towerGaloisGroup₂ (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb))) →
        Finite {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ∧
        Nat.card {f : H →* Multiplicative (ZMod l) | IsOpen (f.ker : Set H)} ≤
          l ^ (((if n = 0 then 2 else 1 : ℤ) + (H.index : ℤ) * (2 * (g : ℤ) - 2 + n)).toNat)

theorem reducedTowerCharacterCountLe_of_count (h : ReducedTowerCharacterCount) : ReducedTowerCharacterCountLe := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC0 hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb H hH
  have e := h hTr hP p l n g hp hl hpl k₁ L A hfin S hC0 hG O hO hIn W hW hS Sb hCb H hH
  exact ⟨Nat.finite_of_card_ne_zero (by rw [e]; exact pow_ne_zero _ hl.ne_zero), le_of_eq e⟩

end G
end PadicSections
