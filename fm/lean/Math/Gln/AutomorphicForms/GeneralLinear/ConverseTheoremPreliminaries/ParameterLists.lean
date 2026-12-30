import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def weightMultiset (a : Multiset (ℕ × ℂ)) : Multiset (ℤ × ℂ) := a.bind fun x => (Multiset.range (x.1 + 1)).map fun i : ℕ => ((x.1 : ℤ) - 2 * i, x.2)
def shR (a : Multiset (ℤ × ℂ)) (y : ℝ) : Multiset (ℤ × ℂ) := a.map fun z => (z.1, z.2 - y)
def IsSignSymmetricList (a : Multiset (ℤ × ℂ)) : Prop := a.map (fun x => (-x.1, x.2)) = a
def WeightMultisetClebschGordan : Prop := Function.Injective weightMultiset ∧ ∀ a b, weightMultiset (tF a b) = (weightMultiset a).bind fun x => (weightMultiset b).map fun y => (x.1 + y.1, x.2 * y.2)
structure ParameterListTensorRules : Prop where
  r : ∀ a b c, tR a b = tR b a ∧ tR (tR a b) c = tR a (tR b c) ∧ tR (a + b) c = tR a c + tR b c ∧ tR {0} a = a ∧
    (tR a b).card = a.card * b.card ∧ (IsSignSymmetricList a → IsSignSymmetricList b → IsSignSymmetricList (tR a b)) ∧ (∀ y, tR (shR a y) b = shR (tR a b) y) ∧
    pR (tR a b) = (pR a).bind fun x => (pR b).map (x + ·)
  f : ∀ a b c, tF a b = tF b a ∧ tF (tF a b) c = tF a (tF b c) ∧ tF (a + b) c = tF a c + tF b c ∧ tF {(0, 1)} a = a ∧
    (∀ z, tF (sc a z) b = sc (tF a b) z) ∧ ∀ x ∈ tF a b, ∃ y ∈ a, ∃ y' ∈ b, x.2 = y.2 * y'.2 ∧ x.1 ≤ y.1 + y'.1
  bind : ∀ (ι : Type) (s : Multiset ι), (∀ g b, tR (s.bind g) b = s.bind fun i => tR (g i) b) ∧
    ∀ g b, tF (s.bind g) b = s.bind fun i => tF (g i) b
  p : ∀ (r : ℝ) a b, r ≠ 0 → pF r (tF a b) = ten (pF r a) (pF r b) ∧ pF r a = (weightMultiset a).map (fun x => x.2 * (r : ℂ) ^ x.1) ∧
    (∀ z, pF r (sc a z) = (pF r a).map (· * z)) ∧ ((∀ x ∈ a, x.1 = 0) → a = (pF r a).map fun z => (0, z))
def bx {A : Type} [AddCommGroup A] (ρ : A) (G : ℤ × A → ℤ) (x : ℤ × A) : ℤ :=
  G (x.1, x.2 - ρ) + G (x.1, x.2 + ρ) - G (x.1 - 1, x.2) - G (x.1 + 1, x.2)
def ShiftedImagesDivisorLemma : Prop := ∀ (A : Type) [AddCommGroup A] (ρ : A) (a b : Multiset (ℤ × A)), (∀ j : ℤ, j • ρ = 0 → j = 0) →
  a.map (fun x => x.2 + x.1 • ρ) = b.map (fun x => x.2 + x.1 • ρ) → a.map (fun x => x.2 - x.1 • ρ) = b.map (fun x => x.2 - x.1 • ρ) →
  ∃ G : ℤ × A →₀ ℤ, ∀ x, (a.count x : ℤ) - b.count x = bx ρ G x
def DivisorSupportSeparatedPoints : Prop := ∀ (A : Type) [AddCommGroup A] (ρ : A) (h : A →+ ℝ) (G : ℤ × A →₀ ℤ), h ρ = 1 / 2 → G ≠ 0 →
  ∃ x y, bx ρ G x ≠ 0 ∧ bx ρ G y ≠ 0 ∧ h y.2 + 1 ≤ h x.2
def SymmetricRealParameterUniqueness : Prop := ∀ a b, IsSignSymmetricList a → IsSignSymmetricList b → pR a = pR b → (∀ x ∈ a + b, |x.2.re| < 1 / 2) → a = b

section
variable {k : Type} [Field k] [NumberField k]
namespace LocalParameterData
variable (Y Y' : LocalParameterData k) (S T : Finset (Pl k)) (s : ℂ)
end LocalParameterData
def Sim (v w : Pl k) : Prop := v.asIdeal.under ℤ = w.asIdeal.under ℤ
namespace Loc
variable (Λ : Loc k)
end Loc
end

def St_sim : Prop := ∀ (k : Type) [Field k] [NumberField k], (∃ l f : Pl k → ℕ, ∀ v, (l v).Prime ∧ 0 < f v ∧ q v = (l v : ℝ) ^ f v ∧ ∀ w, Sim v w ↔ l v = l w) ∧
  (∀ v : Pl k, {w | Sim v w}.Finite) ∧ Infinite (Pl k)

end GeneralLinearForms.ConverseTheoremPreliminaries
