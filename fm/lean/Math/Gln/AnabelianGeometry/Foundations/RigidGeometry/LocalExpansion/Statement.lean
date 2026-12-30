import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.DiscHypotheses
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def GaloisKeepsRegularOverDisc : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ
  (wj : M.SpecialFibrePlace) (tj : F), IsDiscParameter M k τ wj tj → ∀ σ, IsIsometryFixingField k σ → ∀ x, IsRegularOverDisc M wj x → IsRegularOverDisc M wj ((τ σ).σ x)
def PolesOverDiscCleared : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ
  (wj : M.SpecialFibrePlace) (tj : F), IsDiscParameter M k τ wj tj → ∀ a : F, ∃ (m : ℕ) (z : Fin m → Ω), (∀ s, ‖b.j (z s)‖ < 1) ∧
    IsRegularOverDisc M wj ((∏ s, (tj - algebraMap Ω F (z s))) * a)
end PadicSections.G.LocalCurveModels
