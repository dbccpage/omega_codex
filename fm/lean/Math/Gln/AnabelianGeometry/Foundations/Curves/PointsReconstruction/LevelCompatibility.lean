import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.LevelAssembly

noncomputable section
namespace PadicSections
namespace G

def AResIn {K Om : Type} [Field K] [Field Om] [Algebra K Om] {E₂ E₁ : IntermediateField K Om}
    (e : E₂ ≤ E₁) (V : ValuationSubring E₁) : ValuationSubring E₂ :=
  V.comap (IntermediateField.inclusion e).toRingHom

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def IsLevelBijectionFamily (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (bF : ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H →
      APl (FixedFieldInfDelta H) ≃ APl (FixedFieldInfDelta (partner al H)))
    (uF : ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → (ZMod l)ˣ) : Prop :=
  ∀ H hH, ALevOut al z z' H (bF H hH) (uF H hH)

end G

def G.PlaceBijectionCommutesRestriction : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l) (z z'), G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    G.ConjKummerRelationProps al z z' → ∀ bF uF, G.IsLevelBijectionFamily al z z' bF uF →
    ∀ (H₁ H₂ : Subgroup (G.Gal ka₂ K₂ l)) (h₁ : G.IsOpenSub H₁) (h₂ : G.IsOpenSub H₂)
      (e : G.FixedFieldInfDelta H₂ ≤ G.FixedFieldInfDelta H₁) (e' : G.FixedFieldInfDelta (G.partner al H₂) ≤ G.FixedFieldInfDelta (G.partner al H₁))
      (V : G.APl (G.FixedFieldInfDelta H₁)) (W : G.APl (G.FixedFieldInfDelta H₂)), G.AResIn e V.1 = W.1 →
        G.AResIn e' (bF H₁ h₁ V).1 = (bF H₂ h₂ W).1

def G.PlaceBijectionGaloisEquivariant : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : G.Gal ka₂ K₂ l ≃ₜ* G.Gal ka₁ K₁ l) (z z'), G.ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al →
    G.ConjKummerRelationProps al z z' → ∀ bF uF, G.IsLevelBijectionFamily al z z' bF uF →
    ∀ (g : G.Gal ka₂ K₂ l) (H : Subgroup (G.Gal ka₂ K₂ l)) (hH : G.IsOpenSub H)
      (hc : G.IsOpenSub (G.conjSub g H)) (Vt : ValuationSubring (G.M ka₂ K₂ l))
      (Vt' : ValuationSubring (G.M ka₁ K₁ l)) (V : G.APl (G.FixedFieldInfDelta H))
      (W : G.APl (G.FixedFieldInfDelta (G.conjSub g H))),
      G.restrictValuationSubring (G.FixedFieldInfDelta H) Vt = V.1 → G.restrictValuationSubring (G.FixedFieldInfDelta (G.conjSub g H)) (G.galoisImageValuationSubring g Vt) = W.1 →
      G.restrictValuationSubring (G.FixedFieldInfDelta (G.partner al H)) Vt' = (bF H hH V).1 →
      G.restrictValuationSubring (G.FixedFieldInfDelta (G.partner al (G.conjSub g H))) (G.galoisImageValuationSubring (al g) Vt') =
        (bF (G.conjSub g H) hc W).1

def G.ValuationSubringsAsCompatibleFamilies : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → B.IsFunField ka K →
    (∀ V W : ValuationSubring (G.M ka K l),
      (∀ H : Subgroup (G.Gal ka K l), G.IsOpenSub H →
        G.restrictValuationSubring (G.FixedFieldInfDelta H) V = G.restrictValuationSubring (G.FixedFieldInfDelta H) W) → V = W) ∧
    (∀ P : ∀ H : Subgroup (G.Gal ka K l), G.IsOpenSub H → ValuationSubring (G.FixedFieldInfDelta H),
      (∀ H₁ H₂ h₁ h₂ (e : G.FixedFieldInfDelta H₂ ≤ G.FixedFieldInfDelta H₁), G.AResIn e (P H₁ h₁) = P H₂ h₂) →
        ∃ V : ValuationSubring (G.M ka K l), ∀ H hH, G.restrictValuationSubring (G.FixedFieldInfDelta H) V = P H hH) ∧
    (∀ (V : ValuationSubring (G.M ka K l)) (H : Subgroup (G.Gal ka K l)), G.IsOpenSub H →
      (G.restrictValuationSubring (G.FixedFieldInfDelta H) V = ⊤ ↔ V = ⊤))

def G.PlaceBijectionCompatOfParts : Prop :=
  G.PlaceBijectionCommutesRestriction → G.PlaceBijectionGaloisEquivariant → G.ValuationSubringsAsCompatibleFamilies → G.PlaceBijectionsGlue

end PadicSections
end
