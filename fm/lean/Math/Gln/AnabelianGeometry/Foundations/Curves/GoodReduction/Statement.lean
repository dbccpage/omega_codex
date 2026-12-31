import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.InertiaCondition
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def GrdKeeps {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k₁ L)} (O : ValuationSubring k₁) (φ : twT k₁ L A l S ≃+* twT k₁ L A l S) : Prop :=
  (∀ x : L, ∃ y : L, φ (algebraMap L _ x) = algebraMap L _ y) ∧
    ∀ c : k₁, ∃ c' : k₁, φ (algebraMap L _ (algebraMap k₁ L c)) = algebraMap L _ (algebraMap k₁ L c') ∧
      (c ∈ O ↔ c' ∈ O)

def TowerHasGoodReductionAt (l n g : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A] (S : Fin n → HPlace k₁ L) (O : ValuationSubring k₁) : Prop :=
  ∃ W : ValuationSubring (twT k₁ L A l (Set.range S)),
    (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W ↔ c ∈ O) ∧
    (∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O φ → GrdKeeps O φ.symm → W.comap φ.toRingHom = W) ∧
    ∃ (Lb Ab : Type) (_ : Field Lb) (_ : Field Ab) (_ : Algebra (IsLocalRing.ResidueField O) Lb)
      (_ : Algebra Lb Ab) (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Lb),
      HR.IsHyperbolicCurveData (IsLocalRing.ResidueField O) Lb Ab g Sb ∧
    ∃ r : W →+* twT (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      Function.Surjective r ∧ (∀ a : W, r a = 0 ↔ W.valuation (a : twT k₁ L A l (Set.range S)) < 1) ∧
      (∀ (c : k₁) (hc : c ∈ O) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W),
        r ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O ⟨c, hc⟩))) ∧
      (∀ (x : L) (h : algebraMap L _ x ∈ W), ∃ y : Lb, r ⟨_, h⟩ = algebraMap Lb _ y) ∧
      (∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W), r ⟨_, h⟩ = algebraMap Lb _ y) ∧
    ∃ be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
      (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W) (h : σ a ∈ W), r ⟨σ a, h⟩ = be σ (r a)) ∧
      ∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
        ∃ Wq : towerPlace (IsLocalRing.ResidueField O) Lb Ab l (Set.range Sb),
          twOverSet (IsLocalRing.ResidueField O) Lb {Sb i} _ Wq.1 ∧
          (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq

def TowerGoodReduction : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S →
  ∀ O : ValuationSubring k₁, HR.InO k₁ L A l S O →
  TowerHasGoodReductionAt l n g k₁ L A S O

def TowerGoodReductionRankOne : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  TowerHasGoodReductionAt l n g k₁ L A S O

def GoodReductionOfRankOne : Prop := TowerGoodReductionRankOne → TowerGoodReduction

def GoodReductionRankOneOfPicTorsion : Prop := UltralimitFunctionField.PicAll → TowerGoodReductionRankOne

theorem towerGoodReduction_of_picTorsion (hp : UltralimitFunctionField.PicAll) (h1 : GoodReductionRankOneOfPicTorsion) (hr : GoodReductionOfRankOne) : TowerGoodReduction := hr (h1 hp)

end G
end PadicSections
