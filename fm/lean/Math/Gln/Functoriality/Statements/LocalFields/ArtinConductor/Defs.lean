import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor
def InRam (N : Fld) (P : Ideal Zb) (i : ℕ) (g : G) : Prop :=
  ∀ z : 𝓞 N, ∃ y ∈ (P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((z : N) : Qb) - ((z : N) : Qb)
def iOf (N : Fld) (P : Ideal Zb) (g : G) : ℕ := Nat.card {i : ℕ | InRam N P i g}
abbrev InertiaQuotient (x : Pt) (N : Fld) : Type := LocalInertiaGroup x.k x.P ⧸ (Gal N).subgroupOf (LocalInertiaGroup x.k x.P)
def dSum (x : Pt) (N : Fld) : ℕ := ∑ᶠ g : InertiaQuotient x N, iOf N x.P g.out
def artin (x : Pt) (N : Fld) (θ : G → ℂ) : ℂ :=
  (∑ᶠ g : InertiaQuotient x N, (iOf N x.P g.out : ℂ) * (θ 1 - θ g.out)) / Nat.card (InertiaQuotient x N)
def Lev (x : Pt) (N : Fld) : Prop := FiniteDimensional ℚ N ∧ GalOver x.k N
def Fac (x : Pt) (N : Fld) (θ : G → ℂ) : Prop := ∀ g ∈ LocalInertiaGroup x.k x.P, ∀ h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, θ (g * h) = θ g
def HasEpsilonExponent₅ (x : Pt) (θ : G → ℂ) (m : ℝ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ s : ℂ,
  deligneEpsilon x (psi x) (sd x (psi x)) (θ * nrm x.k x.P s) = c * (x.q : ℂ) ^ (-((m : ℂ) * s))
structure EpsilonExponentProperties₂ : Prop where
  uniq : ∀ x θ m m', HasEpsilonExponent₅ x θ m → HasEpsilonExponent₅ x θ m' → m = m'
  add : ∀ (x : Pt) n n' θ θ' m m', IsCh x.k x.P n θ → IsCh x.k x.P n' θ' → HasEpsilonExponent₅ x θ m → HasEpsilonExponent₅ x θ' m' → HasEpsilonExponent₅ x (θ + θ') (m + m')
  exi : ∀ (x : Pt) n θ, IsCh x.k x.P n θ → ∃ m, HasEpsilonExponent₅ x θ m
  twist : ∀ (x : Pt) θ m z, HasEpsilonExponent₅ x θ m → HasEpsilonExponent₅ x (θ * nrm x.k x.P z) m
  ind : ∀ (x y : Pt) n θ m (f : ℕ), x.IsLocalExtension y → y.q = x.q ^ f → IsCh y.k y.P n θ → HasEpsilonExponent₅ y θ m → HasEpsilonExponent₅ x (induceCharacter x.W y.W θ) (f * m)
  one : ∀ (x : Pt) (χ : x.Kˣ →* ℂˣ), Continuous χ → HasEpsilonExponent₅ x (chQ x χ) ((cond x χ : ℝ) + (nPsi x (psi x) : ℝ))
structure RamificationGroupProperties₂ : Prop where
  grp : ∀ x N i, Lev x N → ∃ H : Subgroup G, (∀ g, g ∈ H ↔ g ∈ LocalInertiaGroup x.k x.P ∧ InRam N x.P i g) ∧ LocalInertiaGroup x.k x.P ⊓ Gal N ≤ H ∧
    ∀ d ∈ x.D, ∀ g ∈ H, d * g * d⁻¹ ∈ H
  zero : ∀ x N, Lev x N → ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P 0 g
  mono : ∀ N P i j g, i ≤ j → InRam N P j g → InRam N P i g
  fin : ∀ x N, Lev x N → ∃ b, ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P b g → g ∈ Gal N
  unif : ∀ (x : Pt) (N : Fld) (i : ℕ) (π : 𝓞 N), Lev x N → π ∈ x.P.under (𝓞 N) → π ∉ (x.P.under (𝓞 N)) ^ 2 → ∀ g ∈ LocalInertiaGroup x.k x.P,
    (InRam N x.P i g ↔ ∃ y ∈ (x.P.under (𝓞 N)) ^ (i + 1), ((y : N) : Qb) = g ((π : N) : Qb) - ((π : N) : Qb))
  pGroup₂ : ∀ x N (p : ℕ), Lev x N → p.Prime → (p : Zb) ∈ x.P → ∃ c : ℕ, ∀ g ∈ LocalInertiaGroup x.k x.P, InRam N x.P 1 g → g ^ p ^ c ∈ Gal N
  sum : ∀ x N θ, Lev x N → Fac x N θ → artin x N θ = ∑ᶠ i : ℕ,
    (∑ᶠ g ∈ {g : InertiaQuotient x N | InRam N x.P i g.out}, (θ 1 - θ g.out)) / Nat.card (InertiaQuotient x N)
def Hilb : Prop := ∀ x z : Pt, x.IsLocalExtension z → GalOver x.k z.k →
  nPsi z (psi z) = Nat.card (InertiaQuotient x z.k) * nPsi x (psi x) + dSum x z.k
def Quot : Prop := ∀ (x : Pt) (N N' : Fld) θ, Lev x N → Lev x N' → N ≤ N' → Fac x N θ → artin x N' θ = artin x N θ
def QuotOf : Prop := RamificationGroupProperties₂ → Quot
def HilbOf : Prop := RamificationGroupProperties₂ → Hilb
def ArtinConductorInduction₃ : Prop := ∀ (x y : Pt) (N : Fld) n θ (f : ℕ), x.IsLocalExtension y → y.k ≤ N → Lev x N → y.q = x.q ^ f → IsCh y.k y.P n θ →
  Fac y N θ → Fac x N (induceCharacter x.W y.W θ) ∧ artin x N (induceCharacter x.W y.W θ) + (n * y.W.relIndex x.W : ℕ) * (nPsi x (psi x) : ℂ) =
    f * (artin y N θ + n * (nPsi y (psi y) : ℂ))
def AIndOf : Prop := RamificationGroupProperties₂ → Hilb → ArtinConductorInduction₃
def Chr : Prop := ∀ (x : Pt) (N : Fld) (χ : x.Kˣ →* ℂˣ), Lev x N → Continuous χ → Fac x N (chQ x χ) →
  artin x N (chQ x χ) = cond x χ
def ChrOf : Prop := EpsilonExponentProperties₂ → RamificationGroupProperties₂ → Quot → ArtinConductorInduction₃ → Chr
def EpsilonExponentArtinConductor : Prop := ∀ (x : Pt) (N : Fld) n θ, Lev x N → IsCh x.k x.P n θ → Fac x N θ →
  ∃ a : ℤ, artin x N θ = a ∧ HasEpsilonExponent₅ x θ ((a : ℝ) + n * (nPsi x (psi x) : ℝ))
def EpsilonArtinConductorReduction : Prop := EpsilonExponentProperties₂ → Quot → ArtinConductorInduction₃ → Chr → EpsilonExponentArtinConductor
end WeilDeligneDictionary.EpsilonArtinConductor
