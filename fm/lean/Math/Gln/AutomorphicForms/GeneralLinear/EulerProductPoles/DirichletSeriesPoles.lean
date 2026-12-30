import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.EulerProductPoles
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def St_eul : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ), ∃ C : ℝ, ∀ (S : Finset (Pl k)) (γ : Sys k) (L : ℂ → ℂ), Small S n γ →
  IsEuler S (fun v => eulerFactorPolynomial (γ v)) L → (∀ s : ℂ, 2 < s.re → L s ≠ 0 ∧ AnalyticAt ℂ L s ∧
    HasSum (fun p => lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-s)) (-logDeriv L s)) ∧
  ∀ s : ℂ, 5 / 2 ≤ s.re → ‖logDeriv L s‖ ≤ C ∧ Real.exp (-C) ≤ ‖L s‖ ∧ ‖L s‖ ≤ Real.exp C

structure EulerProductRules (k : Type) [Field k] [NumberField k] : Prop where
  congr : ∀ (S : Finset (Pl k)) E E' L L', (∀ v ∉ S, E v = E' v) → (∀ s : ℂ, 2 < s.re → L s = L' s) → IsEuler S E L → IsEuler S E' L'
  mul : ∀ (S : Finset (Pl k)) (γ γ' : Sys k) L L', IsEuler S (fun v => eulerFactorPolynomial (γ v)) L → IsEuler S (fun v => eulerFactorPolynomial (γ' v)) L' →
    IsEuler S (fun v => eulerFactorPolynomial (γ v + γ' v)) fun s => L s * L' s
  less : ∀ (S S' : Finset (Pl k)) E L, S ⊆ S' → IsEuler S' E L → IsEuler S E fun s => L s * ∏ v ∈ S' \ S, (E v (qs v s))⁻¹
  prod : ∀ (S : Finset (Pl k)) (γ : Sys k) (m : Multiset (ℝ × Sys k)) (L : ℝ × Sys k → ℂ → ℂ) (s : ℂ),
    (∀ v ∉ S, γ v = m.bind fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ))) →
    (∀ x ∈ m, IsEuler S (fun v => eulerFactorPolynomial (x.2 v)) (L x) ∧ 2 + x.1 < s.re) →
    HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (γ v) (qs v.1 s))⁻¹) (m.map fun x => L x (s - x.1)).prod
def AllFieldsEulerProductRules : Prop := ∀ (k : Type) [Field k] [NumberField k], EulerProductRules k

def St_eulPush : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (κ : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k'))
  (γ : Sys k) (L : ℂ → ℂ), QuadLaw k' κ S → Over S S' → IsEuler S' (fun w => eulerFactorPolynomial (res k' γ w)) L →
  IsEuler S (fun v => eulerFactorPolynomial (dbl γ κ v)) L
def PowerSumPolePushforward : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (κ : Pl k → ℂ) (S : Finset (Pl k)) (S' : Finset (Pl k'))
  (γ : Sys k) (I : Set ℝ) (a : ℂ), QuadLaw k' κ S → Over S S' → HasSimplePoleOnLogDerivSeries I S' (ps 1 (res k' γ)) a → HasSimplePoleOnLogDerivSeries I S (ps 1 (dbl γ κ)) a
def EulerProductPoleOrder₂ : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (n m : ℕ) (γ : Sys k) (H : ℂ → ℂ) (u : ℝ) (J : Set ℝ), Small S n γ →
  IsEuler S (fun v => eulerFactorPolynomial (γ v)) (fun s => H s / (s - 1 - u * I) ^ m) → (∀ x ∈ J, AnalyticAt ℂ H (x : ℂ) ∧ H x ≠ 0) →
  HasSimplePoleOnLogDerivSeries J S (ps 1 γ) (if u = 0 then m else 0)
def St_fin : Prop := ∀ (k : Type) [Field k] [NumberField k] (S S' : Finset (Pl k)) (f : PlaceExponentPair k → ℂ) (J : Set ℝ) (a : ℂ), S ⊆ S' →
  (∀ v ∈ S', v ∉ S → ∃ C t : ℝ, (∀ x ∈ J, t < x) ∧ ∀ j, ‖f (v, j)‖ ≤ C * Qp (v, j) ^ t) → (HasSimplePoleOnLogDerivSeries J S f a ↔ HasSimplePoleOnLogDerivSeries J S' f a)
structure PowerSumTensorRules : Prop where
  powerSumTensor : ∀ (a b : Multiset ℂ) (j : ℕ), ((ten a b).map (· ^ j)).sum = (a.map (· ^ j)).sum * (b.map (· ^ j)).sum
  tensor_map_pow : ∀ (a b : Multiset ℂ) (j : ℕ), SatakeSystemBackground.ten (a.map (· ^ j)) (b.map (· ^ j)) = (SatakeSystemBackground.ten a b).map (· ^ j)
  tensor_card : ∀ a b : Multiset ℂ, (SatakeSystemBackground.ten a b).card = a.card * b.card
  sq : ∀ a : Multiset ℂ, SatakeSystemBackground.ten a a = sym2 a + exteriorSquareParameters a
  asP_pow : ∀ (a : Multiset ℂ) (x y : ℂ) (j : ℕ), asP (a.map (· ^ j)) (x ^ j) (y ^ j) = (asP a x y).map (· ^ j)
  asP_add : ∀ (a : Multiset ℂ) (x y : ℂ), asP a x y + asP a y x = (SatakeSystemBackground.ten a a).map (· * x) + (SatakeSystemBackground.ten a a).map (· * y)
  asP_sub : ∀ (a : Multiset ℂ) (x y : ℂ) (j : ℕ),
    ((asP a x y).map (· ^ j)).sum - ((asP a y x).map (· ^ j)).sum = (x ^ j - y ^ j) * (a.map (· ^ (2 * j))).sum
  asP_card : ∀ (a : Multiset ℂ) (x y : ℂ), (asP a x y).card = a.card * a.card
  asP_lt : ∀ (a : Multiset ℂ) (x y : ℂ) (t : ℝ), ‖x‖ = 1 → ‖y‖ = 1 → (∀ z ∈ a, ‖z‖ ^ 2 < t) → ∀ z ∈ asP a x y, ‖z‖ < t
def St_ps : Prop := PowerSumTensorRules

def St_pair : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a b : Sys k), Θ.Cusp S a → Θ.Cusp S b →
  HasSimplePoleOnLogDerivSeries (Ici 1) S (fun p => ps 1 a p * conj (ps 1 b p)) (if EqOff S a b then 1 else 0)
def StrongMultiplicityOneParameters : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a b : Sys k), Θ.Cusp S a → Θ.Cusp S b → EqAlmostEverywhere a b → EqOff S a b
def St_asai : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] (κ : Pl k → ℂ) (T : Finset (Pl k)) (a : Sys k) (l : ℂ),
  QuadLaw k' κ T → ∀ v ∉ T, AsaiAt 1 (res k' a) l v (eulerFactorPolynomial (asP (a v) l (l * κ v))) ∧
    AsaiAt (-1) (res k' a) l v (eulerFactorPolynomial (asP (a v) (l * κ v) l))

end GeneralLinearForms.EulerProductPoles
