import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.TowerBijection
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.AutomorphismFixingPlace

noncomputable section
namespace PadicSections
namespace G
open B

def AkM (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Subfield (M ka K l) :=
  Subfield.closure {c | IsConstM c}

theorem constantField_le_fixK {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    AkM ka K l ≤ (FixedFieldInfDelta H).toSubfield := by
  refine Subfield.closure_le.mpr ?_
  intro c hc g
  exact g.2.2 c hc

def ConstantsInclusion {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    AkM ka K l →+* FixedFieldInfDelta H :=
  Subfield.inclusion (constantField_le_fixK H)

abbrev FixedFieldConstantsAlgebra {ka K : Type} [Finite ka] [Field K] {l : ℕ} (H : Subgroup (Gal ka K l)) :
    Algebra (AkM ka K l) (FixedFieldInfDelta H) :=
  (ConstantsInclusion H).toAlgebra

end G
end PadicSections

namespace PadicSections
namespace G
open B

variable {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}

def PrimePowerLevelRelation (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z : ℕ → M ka₂ K₂ l) (z' : ℕ → M ka₁ K₁ l)
    (H : Subgroup (Gal ka₂ K₂ l)) (j : ℕ) (f : FixedFieldInfDelta H) (f' : FixedFieldInfDelta (partner al H)) : Prop :=
  PrimePowerKummerRelation al z z' (H ⊓ Delta ka₂ K₂ l) j (f : M ka₂ K₂ l) (f' : M ka₁ K₁ l)

end G

def G.ConstantsAlgClosed : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), B.IsFunField ka K →
    IsAlgClosed (G.AkM ka K l) ∧ PadicSections.V.IsAlgebraicOverFiniteField (G.AkM ka K l) ∧
      ((l : ka) ≠ 0 → (l : G.AkM ka K l) ≠ 0)

def G.LevelIsFunctionField : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ), l.Prime →
    (l : ka) ≠ 0 → B.IsFunField ka K → ∀ H : Subgroup (G.Gal ka K l), G.IsOpenSub H →
      letI := G.FixedFieldConstantsAlgebra H
      B.IsFunField (G.AkM ka K l) (G.FixedFieldInfDelta H)

def G.PlacesToValuationSubrings : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (l : ℕ) [Fact l.Prime], PadicSections.V.IsAlgebraicOverFiniteField k → PadicSections.V.IsAlgebraicOverFiniteField k' → B.IsFunField k F →
    B.IsFunField k' F' → ∀ R : F → F' → Prop, G.PlaceBijectionDivisorUnit (k := k) (k' := k') l R →
      ∃ (b : G.APl F ≃ G.APl F') (u : (ZMod l)ˣ), ∀ (f : F) (f' : F'), R f f' →
        ∀ (V : G.APl F) (m m' : ℤ), G.HasOrderAtValuationSubring V.1 f m → G.HasOrderAtValuationSubring (b V).1 f' m' →
          (m' : ZMod l) = (u : ZMod l) * m

end PadicSections
end
