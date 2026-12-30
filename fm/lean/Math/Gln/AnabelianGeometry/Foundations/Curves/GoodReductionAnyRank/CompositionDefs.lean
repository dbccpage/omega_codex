import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositionStatement
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionAnyRank.CompositeValuation

noncomputable section

namespace PadicSections
namespace G

open B

def InertiaConditionResidueCurve : Prop :=
  ∀ (l n : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O O₁ : ValuationSubring k₁) (h : O ≤ O₁)
    (W₁ : ValuationSubring (twT k₁ L A l (Set.range S))),
    (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W₁ ↔ c ∈ O₁) →
    (∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O₁ φ → GrdKeeps O₁ φ.symm → W₁.comap φ.toRingHom = W₁) →
    ∀ (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O₁) Lb] [Algebra Lb Ab]
      (Sb : Fin n → HPlace (IsLocalRing.ResidueField O₁) Lb)
      (r₁ : W₁ →+* twT (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb)),
      (∀ a : W₁, r₁ a = 0 ↔ W₁.valuation (a : twT k₁ L A l (Set.range S)) < 1) →
      (∀ (c : k₁) (hc : c ∈ O₁) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W₁),
        r₁ ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O₁ ⟨c, hc⟩))) →
    ∀ be : towerGaloisGroup₂ k₁ L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb),
      (∀ (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (a : W₁) (h : σ a ∈ W₁), r₁ ⟨σ a, h⟩ = be σ (r₁ a)) →
      (∀ (i : Fin n) (Wp : towerPlace k₁ L A l (Set.range S)), twOverSet k₁ L {S i} _ Wp.1 →
        ∃ Wq : towerPlace (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb),
          twOverSet (IsLocalRing.ResidueField O₁) Lb {Sb i} _ Wq.1 ∧
          (twStab Wp).map be.toMulEquiv.toMonoidHom = twStab Wq) →
    HR.InO k₁ L A l S O → HR.InO (IsLocalRing.ResidueField O₁) Lb Ab l Sb (ResidueValuationSubringOfLe O O₁ h)

def CompositeValuationPreserved : Prop :=
  ∀ (l n : ℕ) (k₁ L A : Type) [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
    (S : Fin n → HPlace k₁ L) (O O₁ : ValuationSubring k₁) (h : O ≤ O₁),
    (∀ τ : k₁ ≃+* k₁, (∀ c, c ∈ O ↔ τ c ∈ O) → ∀ c, c ∈ O₁ ↔ τ c ∈ O₁) →
    ∀ W₁ : ValuationSubring (twT k₁ L A l (Set.range S)),
    (∀ c : k₁, algebraMap L _ (algebraMap k₁ L c) ∈ W₁ ↔ c ∈ O₁) →
    (∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O₁ φ → GrdKeeps O₁ φ.symm → W₁.comap φ.toRingHom = W₁) →
    ∀ (Lb Ab : Type) [Field Lb] [Field Ab] [Algebra (IsLocalRing.ResidueField O₁) Lb] [Algebra Lb Ab]
      (Sb : Fin n → HPlace (IsLocalRing.ResidueField O₁) Lb)
      (r₁ : W₁ →+* twT (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb)),
      Function.Surjective r₁ →
    ∀ hk : (∀ a : W₁, r₁ a = 0 ↔ W₁.valuation (a : twT k₁ L A l (Set.range S)) < 1),
      (∀ (c : k₁) (hc : c ∈ O₁) (h : algebraMap L _ (algebraMap k₁ L c) ∈ W₁),
        r₁ ⟨_, h⟩ = algebraMap Lb _ (algebraMap _ Lb (IsLocalRing.residue O₁ ⟨c, hc⟩))) →
      (∀ (x : L) (h : algebraMap L _ x ∈ W₁), ∃ y : Lb, r₁ ⟨_, h⟩ = algebraMap Lb _ y) →
      (∀ y : Lb, ∃ (x : L) (h : algebraMap L _ x ∈ W₁), r₁ ⟨_, h⟩ = algebraMap Lb _ y) →
    ∀ W' : ValuationSubring (twT (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb)),
      (∀ c : IsLocalRing.ResidueField O₁,
        algebraMap Lb _ (algebraMap _ Lb c) ∈ W' ↔ c ∈ ResidueValuationSubringOfLe O O₁ h) →
      (∀ φ : twT (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb) ≃+*
          twT (IsLocalRing.ResidueField O₁) Lb Ab l (Set.range Sb),
        GrdKeeps (ResidueValuationSubringOfLe O O₁ h) φ → GrdKeeps (ResidueValuationSubringOfLe O O₁ h) φ.symm →
          W'.comap φ.toRingHom = W') →
    ∀ φ : twT k₁ L A l (Set.range S) ≃+* twT k₁ L A l (Set.range S),
      GrdKeeps O φ → GrdKeeps O φ.symm →
        (CompositeValuationRing W₁ r₁ hk W').comap φ.toRingHom = CompositeValuationRing W₁ r₁ hk W'

end G
end PadicSections
