import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.BoundedDegreePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionCount
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section K
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def EqModPowers (p : ℕ) (f f' : F) : Prop := ∃ x : F, x ≠ 0 ∧ f = f' * x ^ p
def PowerInequivalent (p : ℕ) (S : Finset F) : Prop := ∀ f ∈ S, ∀ f' ∈ S, EqModPowers p f f' → f = f'
abbrev BadPlace := {w : M.SpecialFibrePlace // ¬ M.Gd w}
def BadPlaceClasses : Set (Set M.SpecialFibrePlace) := Set.range fun e : BadPlace M => {w' | M.SameChartValues e.1 w'}
def BadPlaceClass (e : BadPlace M) : BadPlaceClasses M := ⟨{w' | M.SameChartValues e.1 w'}, e, rfl⟩
def ComponentClassSpan (p : ℕ) : AddSubgroup (BadPlace M → ZMod p) := AddSubgroup.closure
  {s | (∃ c : Fin M.n → ZMod p, s = fun e => c e.1.1) ∨ ∃ c : BadPlaceClasses M → ZMod p, s = fun e => c (BadPlaceClass M e)}
def HasRootExponents (p : ℕ) (ze : b.O) (f : F) (s : BadPlace M → ZMod p) : Prop :=
  ∃ (y : Fin M.n → F) (h : M.SpecialFibrePlace → F), (∀ i, y i ≠ 0 ∧ (M.V i).valuation (y i ^ p / f - 1) < 1) ∧
    (∀ w, (∀ w', M.SameChartValues w w' → h w ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h w ^ p / f)) 1) ∧ ∀ Q, M.PlaceReducesTo₂ Q w → h w ^ p / f ∈ Q.1) ∧
    (∀ w w', M.SameChartValues w w' → h w = h w') ∧
    ∀ w, y w.1 / h w ∈ M.V w.1 ∧ Val w.2 (M.red w.1 (y w.1 / h w)) (if hw : M.Gd w then 1 else b.r ze ^ (s ⟨w, hw⟩).val)
end K
def ExistsIntegralPrimitiveRoot : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ : Type) [Field Ω] [Field κ] (b : ConstantFieldWithResidueMap l Ω κ) (p : ℕ), p.Prime → ∃ ze : b.O, IsPrimitiveRoot ze.1 p
def GenusNonneg : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (g : ℤ), IsFunField K F → IsGenus K F g → 0 ≤ g
def ScaledResidueOrderFlow : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ), p.Prime →
  (∀ f, HasDivisibleDivisor₂ Ω p f → ∃ s : M.SpecialFibrePlace → ℤ, M.IsResidueOrder f s ∧ M.IsFlow₂ (fun w => (s w : ZMod p))) ∧
  (∀ (f f' : F) (s s' : M.SpecialFibrePlace → ℤ), M.IsResidueOrder f s → M.IsResidueOrder f' s' → M.IsResidueOrder (f / f') (s - s')) ∧ ∀ f f' : F, HasDivisibleDivisor₂ Ω p f → HasDivisibleDivisor₂ Ω p f' → HasDivisibleDivisor₂ Ω p (f / f')
def ScaledResidueOrderFibres : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ), p.Prime → Finite {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} →
  ∀ R : Finset F, (∀ f ∈ R, HasDivisibleDivisor₂ Ω p f) → PowerInequivalent p R → ∃ R' : Finset F, (∀ f ∈ R', HasDivisibleDivisor₂ Ω p f ∧ ∃ s, M.IsResidueOrder f s ∧ ∀ w, (p : ℤ) ∣ s w) ∧ PowerInequivalent p R' ∧
    R.card ≤ Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s ∧ ∃ f s', HasDivisibleDivisor₂ Ω p f ∧ M.IsResidueOrder f s' ∧ ∀ w, s w = s' w} * R'.card
def PicZeroTorsionRepresentatives₂ : Prop := ∀ (Ω F : Type) [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (p : ℕ), p.Prime → IsFunField Ω F → Finite (Pic0Tors Ω F p) →
  ∃ R : Finset F, (∀ f ∈ R, HasDivisibleDivisor₂ Ω p f) ∧ PowerInequivalent p R ∧ R.card = Nat.card (Pic0Tors Ω F p)
def ComponentPicTorsionClass : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ), p.Prime → p ≠ l → (∀ i, Finite (Pic0Tors κ (M.Fb i) p)) →
  ∀ R : Finset F, (∀ f ∈ R, HasDivisibleDivisor₂ Ω p f ∧ ∃ s, M.IsResidueOrder f s ∧ ∀ w, (p : ℤ) ∣ s w) → PowerInequivalent p R →
  ∃ S : Finset F, (∀ f ∈ S, HasDivisibleDivisor₂ Ω p f ∧ M.IsResiduallyPthPower p f) ∧ PowerInequivalent p S ∧ R.card ≤ (∏ i, Nat.card (Pic0Tors κ (M.Fb i) p)) * S.card
def ExistsRootExponents : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ) (ze : b.O), p.Prime → p ≠ l → IsPrimitiveRoot ze.1 p → M.HasLocalUnitUpToPowers p →
  ∀ f, HasDivisibleDivisor₂ Ω p f → M.IsResiduallyPthPower p f → ∃ s, HasRootExponents M p ze f s
def RootExponentsQuotientSpan : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ) (ze : b.O), p.Prime → p ≠ l → IsPrimitiveRoot ze.1 p →
  ∀ (f f' : F) s s', HasRootExponents M p ze f s → HasRootExponents M p ze f' s' → s - s' ∈ ComponentClassSpan M p → HasRootExponents M p ze (f / f') 0
def PowerOfRootExponentsZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ) (ze : b.O), p.Prime → p ≠ l → IsPrimitiveRoot ze.1 p →
  ∀ f, HasRootExponents M p ze f 0 → ∃ x : F, x ≠ 0 ∧ f = x ^ p
def RepresentativesLeFlows : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p : ℕ), p.Prime → Finite {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} →
  ∀ S : Finset (BadPlace M → ZMod p), (∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ ComponentClassSpan M p → s = s') → S.card ≤ Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s}
end PadicSections.G.LocalCurveModels
