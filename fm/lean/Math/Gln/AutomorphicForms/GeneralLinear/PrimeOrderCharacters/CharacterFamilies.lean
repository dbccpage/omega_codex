import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.PrimeOrderCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

structure Tower8 (F : Type) [Field F] [NumberField F] extends Tower F where
  K8 : Type
  [f8 : Field K8]
  [n8 : NumberField K8]
  [a8 : Algebra K4 K8]
  [u8 : IsUnramifiedAtInfinitePlaces K4 K8]
  r8 : Module.finrank K4 K8 = 2
  et : Pl F → ℂ
  T4 : Finset (Pl K4)
  ov4 : Over T2 T4
  sq : ∀ v ∉ T, et v ^ 2 = th v
  law8 : QuadLaw K8 (characterBaseChange K4 (characterBaseChange K2 et)) T4
  cj8 : HasUniformConjugation F → HasUniformConjugation K8
  fine8 : Fine T4
attribute [instance] Tower8.f8 Tower8.n8 Tower8.a8 Tower8.u8

def St_modp : Prop := ∀ p : ℕ, p.Prime → ∃ (C : ℝ) (A : ℕ), ∀ n : ℕ, ∃ (m : ℕ) (G : Subgroup (DirichletCharacter ℂ m)), 0 < m ∧
  Real.log m ≤ C * (n + 1) ^ A ∧ Nat.card G = p ^ n ∧ ∀ χ ∈ G, χ ^ p = 1
def PrimeOrderCharacterFamily₂ : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k : Type) [Field k] [NumberField k], Θ.Chr k → ∀ p : ℕ, p.Prime → ∃ (C : ℝ) (A : ℕ),
  ∀ n : ℕ, ∃ (T : Finset (Pl k)) (J : Multiset (Pl k → ℂ)), J.card = p ^ n ∧ lg T ≤ C * (n + 1) ^ A ∧
    (∀ e ∈ J, Θ.Cusp T (ch e) ∧ (∀ v ∉ T, e v ^ p = 1) ∧ ((J.filter fun e' => ∀ᶠ v in cofinite, e' v = e v).card : ℝ) ≤ C) ∧
    ∀ v ∉ T, ∀ j : ℕ, NumberFieldPlaces.avg J (fun e => e v ^ j) = 0 ∨ NumberFieldPlaces.avg J (fun e => e v ^ j) = 1
def Thin {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (p : ℕ) (f : PlaceExponentPair F → ℂ) : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ S' ⊇ S, ∃ (w : PlaceExponentPair F → ℝ) (r : ℂ), (∀ x : PlaceExponentPair F, x.1 ∉ S' → 0 ≤ w x ∧ (p ∣ (x.2 : ℕ) → w x = 1)) ∧ ‖r‖ ≤ δ ∧
    HasSimplePoleOnLogDerivSeries (Ici 1) S' (fun x => w x * f x) r
def St_z1 : Prop := ∀ (Θ : CuspFormTheory) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) (C : ClosedCuspFamily Θ S) (c : C.B) (p : ℕ), Θ.Ok → Θ.Chr F → p.Prime →
  Thin S p fun x => ps 1 (C.sys c) x * conj (ps 1 (C.sys c) x)

end GeneralLinearForms.PrimeOrderCharacters
