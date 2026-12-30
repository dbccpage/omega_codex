import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.ProductsOverExtensions
import Gln.AutomorphicForms.GeneralLinear.Background.RiemannHypothesisTransfer

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.LargePlaceSets

def PoleProductShiftComparison : Prop := ∀ (A B : Type) [Fintype A] [Fintype B] (H : A → ℂ → ℂ) (u : A → ℝ) (p : A → ℕ) (H' : B → ℂ → ℂ) (u' : B → ℝ) (p' : B → ℕ) (x : B → ℝ) (y : ℝ) (j₀ : B), (∀ i, DifferentiableOn ℂ (H i) {s | 0 < s.re}) →
  (∀ j, DifferentiableOn ℂ (H' j) {s | 0 < s.re}) → (∀ j (s : ℂ), 1 ≤ s.re → H' j s ≠ 0) → (∀ j, x j ≤ y) → y < 1 / 2 → (∀ s : ℂ, 3 < s.re → ∏ i, H i s / (s - 1 - u i * I) ^ p i = ∏ j, H' j (s - x j) / (s - x j - 1 - u' j * I) ^ p' j) →
  p' j₀ ≠ 0 → u' j₀ = 0 → x j₀ = y → y ≤ 0
def InductionShiftsNonneg : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (b : Sys K) (m : Multiset (ℝ × Sys k)), StAt T T' → Over T T' → satakeSystemTheory.Cusp T' b →
  IsSum satakeSystemTheory T m → (∀ v ∉ T, ev m v = ind K b v) → ∀ x ∈ m, 0 ≤ x.1
def InductionHasNoShift : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (b : Sys K) (m : Multiset (ℝ × Sys k)), StAt T T' → Over T T' → satakeSystemTheory.Cusp T' b →
  IsSum satakeSystemTheory T m → (∀ v ∉ T, ev m v = ind K b v) → ∀ x ∈ m, x.1 = 0
def CuspidalInductionHasNoShift : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (S : Finset (Pl k)) (S' : Finset (Pl K)) (c : Sys K), StAt S S' → Over S S' → satakeSystemTheory.Cusp S' c → ∃ m : Multiset (Sys k), (∀ b ∈ m, satakeSystemTheory.Cusp S b) ∧ ∀ v ∉ S, ind K c v = m.bind (· v)
def PartialLFunctionOverExtension : Prop := ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] (S' : Finset (Pl L)) (c : Sys L) (G : ℂ → ℂ), StF k L → satakeSystemTheory.Cusp S' c → IsEuler S' (fun w => eulerFactorPolynomial (c w)) G →
  ∃ (S : Finset (Pl k)) (m : Multiset (Sys k)) (R : Finset (Pl L)), (∀ b ∈ m, satakeSystemTheory.Cusp S b) ∧ IsEuler S (fun v => eulerFactorPolynomial (m.bind (· v))) fun s => G s * ∏ w ∈ R, eulerFactorPolynomial (c w) (qs w s)
def RiemannHypothesisUnshiftedSums : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (m : Multiset (Sys k)) (G : ℂ → ℂ), RiemannHypothesisCuspForms k → (∀ b ∈ m, satakeSystemTheory.Cusp S b) → IsEuler S (fun v => eulerFactorPolynomial (m.bind (· v))) G → MeromorphicOn G {s | 1 / 2 < s.re} →
  ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ G s → G s ≠ 0
def RiemannHypothesisPassesUp : Prop := FieldsBelow.RiemannHypothesisAlongTransfers

end GeneralLinearForms.ProductsFromTransfers
