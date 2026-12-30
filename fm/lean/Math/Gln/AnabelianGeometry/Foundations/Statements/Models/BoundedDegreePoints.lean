import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Models.ValuationRings
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)
section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def ModelGenusCountEquation : Prop := ∃ (p t : ℕ) (g : ℤ) (g' : Fin M.n → ℤ), p.Prime ∧ IsGenus Ω F g ∧ (∀ i, IsGenus κ (M.Fb i) (g' i)) ∧
  Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t ∧ t + ∑ i, g' i = g
def LargerModelsNewPartsGenusZero : Prop := ∀ M' : GaussModel b F, M.ValuationRangeLe M' → ModelGenusCountEquation M' ∧ (∀ i, M'.V i ∉ Set.range M.V → IsGenus κ (M'.Fb i) 0) ∧
  ∀ (N : ℕ) (s : M'.SpecialFibrePlace → ZMod N), M'.IsFlow₂ s → (∀ w, M.IsInheritedBadPlace M' w → s w = 0) → s = 0
def IsDivisorReductionOnDiscs (E : HDiv Ω F) (E' : ∀ i, HDiv κ (M.Fb i)) : Prop := M.IsSupportedOverGoodPoints E ∧ ∀ i W, E' i W = E.sum fun Q m => if M.PlaceReducesTo₂ Q ⟨i, W⟩ then m else 0
end D
def WeightedOrthonormalBasis : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (c : Fin M.n → Ω) (Λ : Submodule Ω F), (∀ i, c i ≠ 0) → FiniteDimensional Ω Λ →
  ∃ e : Fin (Module.finrank Ω Λ) → F, (∀ s, e s ∈ Λ ∧ ∀ i, c i • e s ∈ M.V i) ∧ LinearIndependent κ fun s => fun i => M.red i (c i • e s)
def LocalElementsAreFractions : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (w : M.SpecialFibrePlace), (∀ x, (∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1) → (∀ w', M.SameChartValues w w' → x ∈ M.V w'.1) →
  ∃ s ∈ IntegralOverChart b (M.ch w), s * x ∈ IntegralOverChart b (M.ch w) ∧ Val w.2 (M.red w.1 s) 1) ∧
  ∃ T : Finset F, ∀ Q, M.PlaceReducesTo₂ Q w ↔ ∀ x ∈ T, ∃ c : b.O, Val Q x c.1 ∧ b.r c = 0
def BoundedDegreeModelStatementA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (p t : ℕ) (g : ℤ) (g' : Fin M.n → ℤ), p.Prime → IsGenus Ω F g → (∀ i, IsGenus κ (M.Fb i) (g' i)) →
  Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t → t + ∑ i, g' i ≤ g
def S3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ), IsFunField Ω F → ∃ M : GaussModel b F, LargerModelsNewPartsGenusZero M
def OnA : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (h : F) (E : HDiv Ω F) (s : M.SpecialFibrePlace → ℤ) (N : ℕ), ModelGenusCountEquation M → 0 < N → IsPrincipalDivisorOf h E → M.IsSupportedOverGoodPoints E → M.IsResidueOrder h s →
  (∀ w, ¬ M.Gd w → (N : ℤ) ∣ s w) → ∃ x E', IsPrincipalDivisorOf x E' ∧ M.IsSupportedOverGoodPoints E' ∧ ∀ i, N * M.dg E' i = M.dg E i
def OnB : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F), (∀ x, x ∈ M.SameComponentClasses ↔ ∃ E, M.IsSupportedOverGoodPoints E ∧ (∀ i, M.dg E i = 0) ∧ x = QuotientAddGroup.mk E) ∧
  (∀ E, M.IsSupportedOverGoodPoints E → ∃ E', IsDivisorReductionOnDiscs M E E' ∧ ∀ i, HDiv.deg (E' i) = M.dg E i) ∧ (LargerModelsNewPartsGenusZero M → ∀ M', M.ValuationRangeLe M' → M'.SameComponentClasses ≤ M.SameComponentClasses)
def BoundedDegreePointsHaveLimits : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (d : ℕ) (Q : ℕ → HPlace Ω F) (𝒰 : Ultrafilter ℕ), Ac b.j k τ →
  (∀ n, {P | ∃ σ, IsIsometryFixingField k σ ∧ P = HPlace.push (τ σ) (Q n)}.encard ≤ d) → ∃ P : HPlace Ω F, ∀ x c, Val P x c → ∀ᶠ n in (𝒰 : Filter ℕ), ∃ c', Val (Q n) x c' ∧ ‖b.j (c' - c)‖ < 1
def BoundedDegreeModelStatementB : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (Q Q' : HPlace Ω F), Ac b.j k τ → LargerModelsNewPartsGenusZero M → ∃ N > (0 : ℕ), N • df Q Q' ∈ M.SameComponentClasses
end PadicSections.G.LocalCurveModels.X
