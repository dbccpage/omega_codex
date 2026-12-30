import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def PeriodRelationTransfer : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ : Type) [NormedCommRing R] [Field Ω] [Field κ] (P : HeightTwoPeriodRing k ρ f R)
    (b : ConstantFieldWithResidueMap l Ω κ) (S : Sv P r) (F : Type) [Field F] [Algebra Ω F] (M : GaussModel b F) τ (X : ModelInDiscsAtInfinity M τ S.C) ζ s (V : Submodule ℚ_[l] S.Z),
  M.ActsWithinComponentClasses k τ → AutomorphismActsOnCover S ζ s → (∀ z, S.at z 0 = 0 → s z - z ∈ V) → ∀ (m : ℕ) (p : Fin m → PolarIndex r) (c : Fin m → k.1),
  (∀ v ∈ V, ∑ i, P.al (c i) * S.V.lg (p i) v = 0) → ∀ x : S.K, ∑ i, (c i : ℂ_[l]) * po (S.C.co (S.C.h (ζ x - x))) (p i) = 0
end PadicSections.G.LocalCurveModels
