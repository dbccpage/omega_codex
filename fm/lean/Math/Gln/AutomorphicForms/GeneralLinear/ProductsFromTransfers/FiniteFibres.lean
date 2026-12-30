import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound

def IsobaricSumAsSumOfTerms : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (γ : Sys k) (Y : RealIsobaricSum k), (∀ v ∉ S, Y.HasIsobaricSatakeParameters v (γ v)) →
  ∃ m, IsSum satakeSystemTheory S m ∧ (∀ v ∉ S, ev m v = γ v) ∧ (Y.Unitary → ∀ x ∈ m, x.1 = 0)
def CuspidalLiftHasNoShift : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (e : Sys k) (m : Multiset (ℝ × Sys K)), Over T T' → satakeSystemTheory.Cusp T e →
  IsSum satakeSystemTheory T' m → (∀ w ∉ T', ev m w = res K e w) → ∀ x ∈ m, x.1 = 0
def St_sh : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (b : Sys K) (m : Multiset (ℝ × Sys k)), Over T T' → satakeSystemTheory.Cusp T' b →
  IsSum satakeSystemTheory T m → (∀ v ∉ T, ev m v = ind K b v) → ∀ x ∈ m, |x.1| < 1 / 2
def PoleComparisonOfProducts : Prop := ∀ (A B : Type) [Fintype A] [Fintype B] (H : A → ℂ → ℂ) (u : A → ℝ) (p : A → ℕ) (H' : B → ℂ → ℂ) (u' : B → ℝ) (p' : B → ℕ) (x : B → ℝ), (∀ i, DifferentiableOn ℂ (H i) {s | 0 < s.re}) → (∀ i, H i 1 ≠ 0) →
  (∀ j, DifferentiableOn ℂ (H' j) {s | 0 < s.re}) → (∀ j, |x j| < 1 / 2) → (∀ s : ℂ, 3 < s.re → ∏ i, H i s / (s - 1 - u i * I) ^ p i = ∏ j, H' j (s - x j) / (s - x j - 1 - u' j * I) ^ p' j) →
  (∃ i, p i ≠ 0 ∧ u i = 0) → ∃ j, p' j ≠ 0 ∧ u' j = 0 ∧ x j = 0
def ShiftedPairsEulerProduct : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (n : ℕ) (a b : Fin n → Sys k) (y : Fin n → ℝ), (∀ j, satakeSystemTheory.Cusp S (a j)) → (∀ j, satakeSystemTheory.Cusp S (b j)) →
  ∃ (H : Fin n → ℂ → ℂ) (u : Fin n → ℝ) (p : Fin n → ℕ), (∀ j, DifferentiableOn ℂ (H j) {s | 0 < s.re}) ∧ (∀ j (s : ℂ), 1 ≤ s.re → H j s ≠ 0) ∧ (∀ j, EqOff S (a j) (b j) → p j = 1 ∧ u j = 0) ∧ (∀ j, p j ≠ 0 → u j = 0 → EqOff S (a j) (b j)) ∧
  ∀ s : ℂ, (∀ j, 2 < s.re - y j) → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (∑ j, (ten (a j v.1) ((b j v.1).map (·⁻¹))).map (· * ((q v.1 ^ y j : ℝ) : ℂ))) (qs v.1 s))⁻¹) (∏ j, H j (s - y j) / (s - y j - 1 - u j * I) ^ p j)
def St_adj : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (e : Sys k) (m : Multiset (ℝ × Sys K)) (x : ℝ × Sys K) (m' : Multiset (ℝ × Sys k)), Over T T' → satakeSystemTheory.Cusp T e →
  IsSum satakeSystemTheory T' m → (∀ w ∉ T', ev m w = res K e w) → x ∈ m → IsSum satakeSystemTheory T m' → (∀ v ∉ T, ev m' v = ind K x.2 v) → x.1 = 0 ∧ ∃ x' ∈ m', EqOff T x'.2 e
def St_fib : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (T : Finset (Pl k)) (T' : Finset (Pl K)) (b : ℝ × Sys K), StAt T T' → Over T T' → IsSum satakeSystemTheory T' {b} →
  {x : ShiftedCuspidalTerm T | ∃ m, IsSum satakeSystemTheory T' m ∧ (∀ w ∉ T', ev m w = res K (ev {x.1}) w) ∧ b ∈ m}.Finite

end GeneralLinearForms.ProductsFromTransfers
