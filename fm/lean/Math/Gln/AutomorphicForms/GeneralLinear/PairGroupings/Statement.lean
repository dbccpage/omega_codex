import Gln.AutomorphicForms.GeneralLinear.LogarithmicDerivatives.Defs
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.ProductsAndLifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.PairGroupings
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.LogDerivativeDefs

section
variable {k : Type} [Field k] [NumberField k]
def IsZeroFreePairContinuation (S : Finset (Pl k)) (a b : Sys k) (H : ℂ → ℂ) (u : ℝ) (m : ℕ) : Prop := Cont S a b H u m ∧ Pole S a b u m ∧ ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0
def Tm (Θ : CuspFormTheory) (S : Finset (Pl k)) (a b : Sys k) (m : Multiset (ℝ × Sys k)) : Prop := (∀ x ∈ m, Θ.Cusp S x.2) ∧ Terms S a b m
def tot (m : Multiset (ℝ × Sys k × Sys k)) : Sys k := fun v => m.bind fun x => (ten (x.2.1 v) (x.2.2 v)).map (· * ((q v ^ x.1 : ℝ) : ℂ))
def Two (Θ : CuspFormTheory) (S : Finset (Pl k)) (m m' : Multiset (ℝ × Sys k × Sys k)) : Prop :=
  (∀ x ∈ m + m', Θ.Cusp S x.2.1 ∧ Θ.Cusp S x.2.2) ∧ EqOff S (tot m) (tot m')
def cf (S : Finset (Pl k)) (a b : Sys k) : PlaceExponentPair k → ℂ := lw S fun p => ps 1 a p * ps 1 b p
end

structure MultisetTensorRules (k : Type) [Field k] [NumberField k] : Prop where
  comm : ∀ a b : Multiset ℂ, ten a b = ten b a
  assoc : ∀ a b c : Multiset ℂ, ten (ten a b) c = ten a (ten b c)
  star : ∀ a b : Multiset ℂ, (ten a b).map conj = ten (a.map conj) (b.map conj)
  cc : ∀ a : Sys k, cj (cj a) = a
  dual : ∀ (S : Finset (Pl k)) a b m, Terms S a b m → Terms S (cj a) (cj b) (m.map fun x => (x.1, cj x.2))
  left : ∀ (S : Finset (Pl k)) a b r m, Terms S a b m → ∀ v ∉ S, tot (m.map fun x => (x.1, x.2, r)) v = ten (ten (a v) (b v)) (r v)
  right : ∀ (S : Finset (Pl k)) a b r m, Terms S b r m → ∀ v ∉ S, tot (m.map fun x => (x.1, a, x.2)) v = ten (a v) (ten (b v) (r v))
  four : ∀ (S : Finset (Pl k)) a b c d m m', Terms S a b m → Terms S c d m' → ∀ v ∉ S,
    tot (m.bind fun x => m'.map fun y => (x.1 + y.1, x.2, y.2)) v = ten (ten (a v) (b v)) (ten (c v) (d v))
def MultisetTensorRulesAllFields : Prop := ∀ (k : Type) [Field k] [NumberField k], MultisetTensorRules k
def CuspidalPairFactorData : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a b : Sys k), Θ.Cusp S a → Θ.Cusp S b → ∃ H u m, IsZeroFreePairContinuation S a b H u m
def St_grp : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (m m' : Multiset (ℝ × Sys k × Sys k)) (H : ℝ × Sys k × Sys k → ℂ → ℂ)
  (u : ℝ × Sys k × Sys k → ℝ) (e : ℝ × Sys k × Sys k → ℕ) (σ₀ : ℝ), (∀ x ∈ m + m', Cont S x.2.1 x.2.2 (H x) (u x) (e x) ∧ x.1 ≤ σ₀) → EqOff S (tot m) (tot m') →
  ∀ s : ℂ, σ₀ < s.re → (m.map fun x => H x (s - x.1)).prod * (m'.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod =
    (m'.map fun x => H x (s - x.1)).prod * (m.map fun x => (s - x.1 - 1 - u x * I) ^ e x).prod
def St_pole : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) m m' (Y : ℝ), Two Θ S m m' → (∀ x ∈ m, x.1 ≤ Y) →
  (∃ x ∈ m, x.1 = Y ∧ EqOff S x.2.2 (cj x.2.1)) → (∀ x ∈ m', x.1 < 1 + Y) → ∃ x ∈ m', x.1 = Y ∧ EqOff S x.2.2 (cj x.2.1)
def St_sh : Prop := ∀ (Θ : CuspFormTheory) (k : Type) [Field k] [NumberField k], Θ.CuspClosureRules k → ∀ (S : Finset (Pl k)) a b m, Θ.Cusp S a → Θ.Cusp S b → Tm Θ S a b m →
  (∀ x ∈ m, x.1 < 1) ∧ ∃ x ∈ m, 0 ≤ x.1 ∧ ∀ y ∈ m, y.1 ≤ x.1
def CuspidalCoefficientSeries : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a : Sys k), Θ.Cusp S a → ∃ C : ℝ, ∀ x : ℝ, 1 < x →
  Summable (fun p => ‖cf S a (cj a) p‖ * Qp p ^ (-x)) ∧ ∑' p, ‖cf S a (cj a) p‖ * Qp p ^ (-x) ≤ 1 / (x - 1) + C
def St_ser : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (a b : Sys k) H u m, Θ.Cusp S a → Θ.Cusp S b → IsZeroFreePairContinuation S a b H u m →
  Ser Qp (cf S a b) (nl H u m) ∧ ∃ C : ℝ, ∀ s : ℂ, 1 < s.re → ‖nl H u m s‖ ≤ 1 / (s.re - 1) + C

end GeneralLinearForms.PairGroupings
