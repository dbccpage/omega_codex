import Gln.AutomorphicForms.GeneralLinear.RankinSelbergDefinitions.Defs

open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Regular
abbrev Lists (k : Type) [Field k] [NumberField k] : Type := RamanujanSelberg.Pl k → Multiset ℂ
variable {k : Type} [Field k] [NumberField k]

def HasPartialEulerProduct₂ (V : Finset (RamanujanSelberg.Pl k)) (A : Lists k) (s x : ℂ) : Prop :=
  HasProd (fun v : {v // v ∉ V} => ((A v.1).map fun z : ℂ => 1 - z * (RamanujanSelberg.q v.1 : ℂ) ^ (-s)).prod⁻¹) x
def Factor (a : ℂ → ℂ) : Prop := Differentiable ℂ a ∧ ∃ T : ℝ, ∀ s : ℂ, T < |s.im| → a s ≠ 0
def EntireWithFunctionalEquation (V : Finset (RamanujanSelberg.Pl k)) (A A' : Lists k) (a b : ℂ → ℂ) (c : ℂ) (N : ℝ) : Prop := c ≠ 0 ∧ ∃ L L' : ℂ → ℂ,
  Differentiable ℂ L ∧ Differentiable ℂ L' ∧ (∀ s : ℂ, 2 < s.re → HasPartialEulerProduct₂ V A s (L s) ∧ HasPartialEulerProduct₂ V A' s (L' s)) ∧
  ∀ s : ℂ, L (1 - s) * b s = c * (N : ℂ) ^ s * a s * L' s
def scale (x : RamanujanSelberg.Pl k → ℂ) (A : Lists k) : Lists k := fun v => (A v).map (x v * ·)
def times (A B : Lists k) : Lists k := fun v => (A v).bind fun x => (B v).map (x * ·)
def phases {d : ℕ} (t : RamanujanSelberg.Pl k → Fin d → ℝ) : Lists k := fun v =>
  ∑ i, {(RamanujanSelberg.q v : ℂ) ^ (t v i * Complex.I), (RamanujanSelberg.q v : ℂ) ^ (-(t v i * Complex.I))}
def monic (a : Multiset ℂ) : ℂ[X] := (a.map fun z : ℂ => X - C z).prod
def Power (v : RamanujanSelberg.Pl k) (a : ℕ) (σ : Gal(AlgebraicClosure k/k)) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure k)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ a ∈ P
def Denom (β : Lists k) : Prop := ∃ B : ℕ, ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ (p : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ),
  ∀ z ∈ β v, ‖ι.symm ((RamanujanSelberg.q v : ℂ) ^ B * z)‖ ≤ 1
def Size (β : Lists k) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ B : ℕ, ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ z ∈ β v, ‖σ z‖ ≤ RamanujanSelberg.q v ^ B
structure Arith (n : ℕ) (β : Lists k) : Prop where
  iso : ∀ (p : ℕ) [Fact p.Prime], Nonempty (PadicAlgCl p ≃+* ℂ)
  rat : ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ᶠ v in cofinite, (β v).card = n ∧ ∀ j, (monic (β v)).coeff j ∈ M
  denom : Denom β
  size : Size β
  gal : ∀ ι : PadicAlgCl 2 ≃+* ℂ, ∃ r : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl 2), Continuous r ∧
    ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ σ, (Power v 1 σ → r σ = 1) ∧
      (Power v (Ideal.absNorm v.asIdeal) σ → (r σ⁻¹).val.charpoly.map (ι : PadicAlgCl 2 →+* ℂ) = monic (β v))
def ConverseHypothesis (V : Finset (RamanujanSelberg.Pl k)) (A A' : Lists k) (h : ℂ → ℂ) : Prop := ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
  (∀ a : ℝ, ∃ (K : ℝ) (n : ℕ), ∀ s : ℂ, |s.re| ≤ a → ‖Λ s‖ ≤ K * (1 + |s.im|) ^ n) ∧
  ∀ s : ℂ, 3 ≤ s.re → ∃ y, HasPartialEulerProduct₂ V A s (Λ s) ∧ HasPartialEulerProduct₂ V A' s y ∧ Λ (1 - s) = h s * y

structure Family (d : ℕ) (V : Finset (RamanujanSelberg.Pl k)) : Type 1 where
  T : Type
  (A A' : T → Lists k)
  N : T → ℝ
  ε : T → ℂ
  pos (τ) : 0 < N τ
  small (τ v) : ∀ z ∈ A τ v + A' τ v, ‖z‖ ^ 2 < RamanujanSelberg.q v
  form (τ) : ∃ (f : RamanujanSelberg.Form k) (c : RamanujanSelberg.Pl k ≃ RamanujanSelberg.Pl k), (∀ v, RamanujanSelberg.q (c v) = RamanujanSelberg.q v) ∧
    ∀ᶠ v in cofinite, RamanujanSelberg.Sat v f.φ (A τ v) ∧ A' τ v = (A τ v).map (starRingEnd ℂ) ∧ A' τ v = A τ (c v)
  arith (τ) : ∃ n m : ℕ, Arith n (scale (fun v => (RamanujanSelberg.q v : ℂ) ^ m) (A τ))
  fe : ∃ a b, Factor a ∧ Factor b ∧ ∀ τ, EntireWithFunctionalEquation V (A τ) (A' τ) a b (ε τ) (N τ)
  twist (e : RamanujanSelberg.Form k) (x : RamanujanSelberg.Pl k → ℂ) : e.n = 1 → (∀ v ∉ V, RamanujanSelberg.Sat v e.φ {x v}) →
    ∃ a b, Factor a ∧ Factor b ∧ ∀ τ, ∃ c, EntireWithFunctionalEquation V (scale x (A τ)) (scale x⁻¹ (A' τ)) a b c (N τ)
  converse (t : RamanujanSelberg.Pl k → Fin d → ℝ) (g : ℂ → ℂ) :
    (∀ τ, ConverseHypothesis V (times (phases t) (A τ)) (times (phases t) (A' τ)) fun s => g s * (ε τ * (N τ : ℂ) ^ s) ^ (2 * d)) →
    ∃ Y : RamanujanSelberg.RealIsobaricSum k, ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (phases t v)

def Families : Prop := ∀ d ≥ 1, ∀ S : Finset Nat.Primes, S.Nonempty → ∃ (k : Type) (_ : Field k) (_ : NumberField k) (V : Finset (RamanujanSelberg.Pl k)),
  Module.finrank ℚ k = 4 ∧ (∀ p ∈ S, 4 ≤ {v : RamanujanSelberg.Pl k | ((p : ℕ) : 𝓞 k) ∈ v.asIdeal}.ncard) ∧
  (∀ v, v ∈ V ↔ ∃ p ∈ S, ((p : ℕ) : 𝓞 k) ∈ v.asIdeal) ∧ Nonempty (Family d V)

end GeneralLinearForms.Regular
