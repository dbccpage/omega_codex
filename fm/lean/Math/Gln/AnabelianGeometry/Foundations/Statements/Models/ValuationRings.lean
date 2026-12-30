import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
def FiniteFunctionsForValuationRings : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (t h : F), IsFunField Ω F → Transcendental Ω t → h ≠ 0 → ∃ S : Finset (Ω × Ω × ℤ), ∀ V : ValuationSubring F,
  (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → ∃ q ∈ S, V.valuation (h ^ (Module.finrank Ω⟮t⟯ F).factorial) = V.valuation (algebraMap Ω F q.1 * (t - algebraMap Ω F q.2.1) ^ q.2.2)
def GaussModel.HasLocalUnitUpToPowers {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (p : ℕ) : Prop :=
  ∀ f, HasDivisibleDivisor₂ Ω p f → M.IsResiduallyPthPower p f → ∀ w, ∃ h, (∀ w', M.SameChartValues w w' → h ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h ^ p / f)) 1) ∧ ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1
def ModelExistenceStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), IsFunField Ω F → ∃ p : ℕ, p.Prime ∧ p ≠ l ∧ ∃ M : GaussModel b F, ∀ M', M.ValuationRangeLe M' → M'.HasLocalUnitUpToPowers p
def ValuationRingModelStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p t : ℕ) (g : ℤ) (g' : Fin M.n → ℤ), p.Prime → p ≠ l → IsGenus Ω F g → (∀ i, IsGenus κ (M.Fb i) (g' i)) → M.HasLocalUnitUpToPowers p →
  Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t → t + ∑ i, g' i = g ∧ ∀ s : M.SpecialFibrePlace → ZMod p, M.IsFlow₂ s → ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w
end PadicSections.G.LocalCurveModels
