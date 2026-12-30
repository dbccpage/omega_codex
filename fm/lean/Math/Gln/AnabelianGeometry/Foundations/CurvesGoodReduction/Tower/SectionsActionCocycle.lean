import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import Gln.AnabelianGeometry.Foundations.HyperellipticJacobian.DecompositionGroupAction

noncomputable section

namespace PadicSections
namespace V

section At
variable (L FL F E : Type) [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] (p : ℕ)

def TowSt_SecAt : Prop :=
  ∀ V : B.HPlace L FL, V.deg = 1 →
    ∃ (W : ValuationSubring (TowerField₂ L F E p))
      (s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)),
      TowOver p V W ∧ TowIsSec (FL := FL) p s W

def TowSt_ActAt : Prop :=
  ∀ (s₀ : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (W₀ : ValuationSubring (TowerField₂ L F E p)),
    TowIsSec (FL := FL) p s₀ W₀ →
    ∃ α : B.AbsGaloisGroup L →* MulAut (TowGrp L F E p), K.S3ActBy s₀ α ∧ ∀ γ, Continuous (α γ)

def SectionQuotientInTowerGroup : Prop :=
  ∀ (s₀ s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p))
    (W₀ W : ValuationSubring (TowerField₂ L F E p)),
    TowIsSec (FL := FL) p s₀ W₀ → TowIsSec (FL := FL) p s W →
    ∃ c : B.AbsGaloisGroup L → TowGrp L F E p, K.IsSectionCocycle s₀ s c

def TowSt_Pts (V₀ : B.HPlace L FL) (W₀ : ValuationSubring (TowerField₂ L F E p))
    (s₀ : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)) (pt : ℕ → B.HPlace L FL)
    (W : ℕ → ValuationSubring (TowerField₂ L F E p))
    (s : ℕ → B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p))
    (α : B.AbsGaloisGroup L →* MulAut (TowGrp L F E p)) (c : ℕ → B.AbsGaloisGroup L → TowGrp L F E p) : Prop :=
  V₀.deg = 1 ∧ TowOver p V₀ W₀ ∧ TowIsSec (FL := FL) p s₀ W₀ ∧
    (∀ i, (pt i).deg = 1 ∧ TowOver p (pt i) (W i) ∧ TowIsSec (FL := FL) p (s i) (W i)) ∧
    K.S3ActBy s₀ α ∧ ∀ i, K.IsSectionCocycle s₀ (s i) (c i)

end At

def TowerSectionsExist : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → TowSt_SecAt L FL F E p

def TowerSectionActionContinuous : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → TowSt_ActAt L FL F E p

def TowerSectionCocycleDefined : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → SectionQuotientInTowerGroup L FL F E p

def TowerResidueActionAlmostAll : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ S₀ : Finset ℕ, p ∈ S₀ ∧ ∀ S : Finset ℕ, S₀ ⊆ S →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c →
      J.HasResidueActionOutside L S (TowGrp L F E p) α c (B.HPlace L FL) pt

def TowerKrullTopology : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c →
      J.TowerTopologicalGroup L (TowGrp L F E p) α c

def TowerKummerDivisibility : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ g : ℕ, B.IsGenus L FL (g : ℤ) → 2 ≤ g →
    ∀ V₀ W₀ s₀ pt W s α c, TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c → Function.Injective pt →
      B.KummerConjSectionsAbelJacobiDivisible p L (TowGrp L F E p) α c

def TowerGroupProPSurfacePresentation : Prop :=
  ∀ (L FL F E : Type) [Field L] [NumberField L] [Field FL] [Field F] [Field E] [Algebra L FL]
    [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E], TowHyp L FL F E →
    ∀ p : ℕ, p.Prime → ∀ g : ℕ, B.IsGenus L FL (g : ℤ) →
      ∃ x : Fin g × Bool → TowGrp L F E p, IsPresented p (TowGrp L F E p) x {surfaceWord g}

section Glue
variable {L FL F E : Type} [Field L] [Field FL] [Field F] [Field E] [Algebra L FL]
  [Algebra (AlgebraicClosure L) F] [Algebra FL F] [Algebra F E] {p : ℕ}

theorem TowSt_cocycle {s₀ s : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)}
    {α : B.AbsGaloisGroup L →* MulAut (TowGrp L F E p)} {c : B.AbsGaloisGroup L → TowGrp L F E p}
    (hα : K.S3ActBy s₀ α) (hc : K.IsSectionCocycle s₀ s c) : IsCocycle α c := by
  intro g h
  refine AlgEquiv.ext fun a => ?_
  show (c (g * h)) a = (c g) ((α g (c h)) a)
  rw [hc, hα, hc, hc, map_mul, map_mul]
  simp [RingEquiv.symm_apply_apply]
  rfl

theorem TowSt_stages {V₀ : B.HPlace L FL} {W₀ : ValuationSubring (TowerField₂ L F E p)}
    {s₀ : B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)} {pt : ℕ → B.HPlace L FL}
    {W : ℕ → ValuationSubring (TowerField₂ L F E p)}
    {s : ℕ → B.AbsGaloisGroup L →* (TowerField₂ L F E p ≃+* TowerField₂ L F E p)}
    {α : B.AbsGaloisGroup L →* MulAut (TowGrp L F E p)} {c : ℕ → B.AbsGaloisGroup L → TowGrp L F E p}
    (S : Finset ℕ) (h : TowSt_Pts L FL F E p V₀ W₀ s₀ pt W s α c)
    (hR : J.HasResidueActionOutside L S (TowGrp L F E p) α c (B.HPlace L FL) pt)
    (hT : J.TowerTopologicalGroup L (TowGrp L F E p) α c) (hK : B.KummerConjSectionsAbelJacobiDivisible p L (TowGrp L F E p) α c) :
    (∀ i, IsCocycle α (c i)) ∧ B.UnrStage L S (TowGrp L F E p) α c ∧
      B.ContStage L (TowGrp L F E p) α c ∧
      B.SpecStage L S (TowGrp L F E p) α c (B.HPlace L FL) pt ∧ B.KummerTwistedSectionsFinitelyManyPoints L (TowGrp L F E p) α c := by
  have hc : ∀ i, IsCocycle α (c i) := fun i => TowSt_cocycle h.2.2.2.2.1 (h.2.2.2.2.2 i)
  obtain ⟨h1, h2, h3, h4, -⟩ := J.quadraticRootsNoRelationOffAntidiagonal_stages p hc hR hT hK
  exact ⟨hc, h1, h2, h3, h4⟩

end Glue

end V
end PadicSections
