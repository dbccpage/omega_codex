import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.EulerProductPoles
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def CuspSystemInClosedFamily : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (x : Sys F), Θ.CuspClosureRules F → ProdOff Θ S → Θ.Cusp S x →
  ∃ (C : ClosedCuspFamily Θ S) (X : C.B), EqOff S (C.sys X) x
def St_indep : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.Ok → LinearIndependent ℂ C.fn
def ClosedFamilyProductTerms : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.Ok → ∀ c d m, C.Tm c d m →
  (∀ (i : ℕ) (p : PlaceExponentPair F), p.1 ∉ S → ps i (C.sys c) p * ps i (C.sys d) p =
    (m.map fun x => ((Qp p ^ ((i : ℝ) * x.1) : ℝ) : ℂ) * ps i (C.sys x.2) p).sum) ∧
  (∀ m', C.Tm c d m' → m' = m) ∧ (m.map fun x => (-x.1, x.2)) = m ∧ C.Tm d c m
def ClosedFamilyHeightsConstant : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.CuspClosureRules F → ∀ c, ∃ h : Multiset ℝ,
  ∀ v ∉ S, (C.sys c v).map (fun z => Real.log ‖z‖ / Real.log (q v)) = h
def St_lev : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.CuspClosureRules F → ∀ c, ∃ l η : ℝ, 0 ≤ l ∧ l < 1 / 2 ∧ 0 < η ∧ IsLev S (C.sys c) l ∧
  ∀ v ∉ S, ∀ z ∈ C.sys c v, ‖z‖ = q v ^ l ∨ ‖z‖ ≤ q v ^ (l - η)
def St_term : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.Ok → ∀ c d m (l l' : ℝ), C.Tm c d m → IsLev S (C.sys c) l →
  IsLev S (C.sys d) l' → ∀ x ∈ m, |x.1| ≤ l ∧ |x.1| ≤ l' ∧ ∀ t, IsLev S (C.sys x.2) t → |x.1| + t ≤ l + l'
def St_ord : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)), Θ.Ok → ∃ o : ℝ → Sys F → ℤ,
  (∀ w a, Θ.Cusp S a → 0 < o w a → w = 0 ∧ EqOff S a one) ∧ ∀ a b m, Θ.Cusp S a → Θ.Cusp S b → Terms S a (cj b) m →
    (∀ x ∈ m, Θ.Cusp S x.2 ∧ |x.1| < 1 / 2) → ∀ w : ℝ,
      (w = 0 → (m.map fun x => o (w - x.1) x.2).sum = if EqOff S a b then 1 else 0) ∧
      (0 < w → (m.map fun x => o (w - x.1) x.2).sum = 0) ∧ (w < 0 → (m.map fun x => o (w - x.1) x.2).sum ≤ 0)
def TwistingCharactersFinite : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S), Θ.Ok → ∀ c d, ∃ G : Finset C.B,
  ∀ (T : Finset (Pl F)) (e : Pl F → ℂ), Θ.Cusp T (ch e) → EqAlmostEverywhere (tw (C.sys c) e) (C.sys d) → ∃ g ∈ G, EqAlmostEverywhere (C.sys g) (ch e)

end GeneralLinearForms.EulerProductPoles
