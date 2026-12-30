import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def Tor (n : ℕ) : Set (Fin n → ℂ) := {β | ∀ i, β i ≠ 0}
def LPf {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop := ∃ (p : MvPolynomial (Fin n) ℂ) (N : ℕ), ∀ β ∈ Tor n, f β * (∏ i, β i) ^ N = MvPolynomial.eval β p
def IsZariskiDenseSet {n : ℕ} (D : Set (Fin n → ℂ)) : Prop := ∀ p : MvPolynomial (Fin n) ℂ, (∀ x ∈ D, MvPolynomial.eval x p = 0) → p = 0
def ItD : ∀ n : ℕ, Set (Fin n → ℂ) → Prop
  | 0, D => D.Nonempty
  | n + 1, D => ∃ D' : Set (Fin n → ℂ), ItD n D' ∧ ∀ x ∈ D', {t : ℂ | (Fin.snoc x t : Fin (n + 1) → ℂ) ∈ D}.Infinite
def GammaPolynomialIdentity {n : ℕ} (lam : ℂ) (Γ : ℂ → ℂ) (P Q : Fin n → ℂ[X]) (β : Fin n → ℂ) (c₀ : ℂ) : Prop := ∃ (i i' : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ →
  Γ x * (∏ j, (P j).eval (β j * (lam / x))) * (lam / x) ^ i = c₀ * (∏ j, (Q j).eval (β j * (lam / x))) * (lam / x) ^ i'

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
def pw {A : ℕ} (z : Fin A → ℝ) : Sys k := fun u => Finset.univ.val.map fun j => (((q u) ^ (-z j) : ℝ) : ℂ)
def bj (v : Pl k) {A : ℕ} (βd : List ℂ) (z : Fin A → ℝ) : Fin n → ℂ := fun i => (βd ++ List.ofFn fun j => (((q v) ^ (-z j) : ℝ) : ℂ)).getD i.val 0

variable [AdeleTopologyProperties k]
structure IsLaurentWhittakerFamily (v : Pl k) (c : k) (S : Finset (Pl k)) (Wb : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ) (t₁ : v.adicCompletion k) : Prop where
  t1 : t₁ ≠ 0
  wh : ∀ β ∈ Tor n, IsLocalWhittakerType v c (Wb β) ∧ IsCongruenceRightInvariant v t₁ (Wb β)
  lp : ∀ g, LPf fun β => Wb β g
  ch : ∃ D ⊆ Tor n, IsZariskiDenseSet D ∧ ∀ β ∈ D, ∃ (z : Fin n → ℝ) (Φ : G k n → ℂ) (κ : G k n → ℂ), (∀ j, β j = (((q v) ^ (-z j) : ℝ) : ℂ)) ∧ AA c S (pw z) Φ ∧ WhittakerFactorsAtPlace₂ v c Φ (Wb β) κ
  fu : ∀ (d : Form k) (βd : List ℂ) (ad : Sys k) (A : ℕ), d.n + A = n → HasIwahoriExponents v d βd → Par d S ad → ∃ (z : Fin A → ℝ) (μd : GL (Fin n) (v.adicCompletion k) →₀ ℂ) (Φ : G k n → ℂ) (κ : G k n → ℂ),
    AA c S (ad + pw z) Φ ∧ WhittakerFactorsAtPlace₂ v c Φ (act μd (Wb (bj v βd z))) κ
structure IsFactoredInducedModel (v : Pl k) (c : k) (S : Finset (Pl k)) (f : Form k) (af : Sys k) {B : ℕ} (z' : Fin B → ℝ) (Ξ : G k m → ℂ) (w' : GL (Fin m) (v.adicCompletion k) → ℂ) (κ' : G k m → ℂ) : Prop where
  h : f.n + B = m
  par : Par f S af
  aa : AA c S (af + pw z') Ξ
  fk : WhittakerFactorsAtPlace₂ v c Ξ w' κ'

def ExistsModelFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (c : k) (S : Finset (Pl k)), 0 < n → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) →
  ∃ (Wb : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ) (t₁ : v.adicCompletion k), IsLaurentWhittakerFamily v c S Wb t₁
def ExistsPaddedFormData : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (v : Pl k) (m B : ℕ) (c : k) (S : Finset (Pl k)) (f : Form k) (af : Sys k), f.n + B = m → v ∈ S → IsUnramifiedCharacterOff c (S : Set (Pl k)) → Par f S af →
  ∃ (z' : Fin B → ℝ) (Ξ : G k m → ℂ) (w' : GL (Fin m) (v.adicCompletion k) → ℂ) (κ' : G k m → ℂ), IsFactoredInducedModel v c S f af z' Ξ w' κ'

end GeneralLinearForms.GammaMultiplicativity
