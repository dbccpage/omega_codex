import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

def ExistsSeparatingChart : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F)
  (S : Finset M.SpecialFibrePlace) (w : M.SpecialFibrePlace), ∃ (u' : F) (h : IsFunField Ω F ∧ Transcendental Ω u' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b u' U ↔ ∃ i, M.V i = U),
    IntegralOverChart b u' = IntegralOverChart b (M.ch w) ∧ (∀ P : HPlace Ω F, M.ch w ∈ P.1 ↔ u' ∈ P.1) ∧ (∀ i, Algebra.IsSeparable κ⟮M.red i u'⟯ (M.Fb i)) ∧
    (∀ x : M.SpecialFibrePlace, M.red x.1 (M.ch w) ∈ x.2.1 ↔ M.red x.1 u' ∈ x.2.1) ∧
    ∃ c : b.O, Val w.2 (M.red w.1 u') (b.r c) ∧ ∀ x ∈ S, x ≠ w → M.red x.1 (M.ch w) ∈ x.2.1 → ¬ M.SameChartValues w x → ¬ Val x.2 (M.red x.1 u') (b.r c)

def WholeDiscIdentity : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F),
  (∀ i, Algebra.IsSeparable κ⟮M.red i M.t⟯ (M.Fb i)) → ∀ (a : F) (E : HDiv Ω F) (cc : Fin M.n → Ω) (E' : ∀ i, HDiv κ (M.Fb i)) (c : b.O),
  IsPrincipalDivisorOf a E → (∀ i, IsPrincipalDivisorOf (M.red i (algebraMap Ω F (cc i) * a)) (E' i)) →
  (E.sum fun Q m => if ∃ z : b.O, Val Q M.t z.1 ∧ b.r z = b.r c then m else 0) =
    ∑ i, (E' i).sum fun W m => if Val W (M.red i M.t) (b.r c) then m else 0

end PadicSections.G.LocalCurveModels
