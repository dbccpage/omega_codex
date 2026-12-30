import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DiscDegree
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def BadPlacesInMonicChart : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite → ∃ m : Polynomial b.O, m.Monic ∧ 0 < m.natDegree ∧
    (∀ w : M.SpecialFibrePlace, ¬ M.Gd w → M.red w.1 (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ w.2.1) ∧
    ∀ i, ∃ P : HPlace κ (M.Fb i), M.red i (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∉ P.1
def SectionWithPrescribedZeros : Prop := ∀ (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L], IsFunField K L →
  ∀ (Z : HDiv K L) (B : Finset (HPlace K L)) (P : HPlace K L), 0 ≤ Z → P ∉ B → (∀ W ∈ B, Z W = 0) →
    ∃ φ : L, φ ≠ 0 ∧ (∀ W, W ≠ P → ∀ π, IsUnif W π → W.1.valuation φ ≤ W.1.valuation π ^ (Z W)) ∧ ∀ W ∈ B, Val W φ 1
end PadicSections.G.LocalCurveModels
