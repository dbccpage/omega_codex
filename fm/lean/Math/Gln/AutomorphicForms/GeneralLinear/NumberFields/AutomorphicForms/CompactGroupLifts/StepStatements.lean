import Gln.AutomorphicForms.GeneralLinear.Assembly.Theorems.Lifts
import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.Progression
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.WhittakerRays (HasRationalZetaIntegral)
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open Maass.Further.Relation (HasOrder point)

section
variable {k : Type} [Field k] [NumberField k]
def Poles (v : Pl k) (o : ℂ → ℤ) (β : Multiset ℂ) : Prop := ∀ z, (β.count z : ℤ) = if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o z else 0
def Has (Y : RealIsobaricSum k) (γ : Sys k) : Prop := Y.Unitary ∧ ∀ᶠ u in cofinite, Y.HasIsobaricSatakeParameters u (γ u)
def IsLr (γ : Sys k) (v : Pl k) (β : Multiset ℂ) : Prop := haveI := Main.Top.s_Ra_adelesLocallyCompact k
  ∃ (Y : RealIsobaricSum k) (o : Fin Y.r → ℂ → ℤ), Has Y γ ∧ (∀ i, HasRationalZetaIntegral v (Y.f i) (o i)) ∧ Poles v (∑ i, o i) β
def lr (γ : Sys k) : Sys k := fun v => if h : ∃ β, IsLr γ v β then h.choose else 0
def sm (γ : Sys k) (p : Nat.Primes) (j : ℕ) : ℂ :=
  ∑ᶠ v ∈ {v : Pl k | ((p : ℕ) : 𝓞 k) ∈ v.asIdeal}, if primeDegreeK v ∣ j then primeDegreeK v * ps (j / primeDegreeK v) (γ v) else 0
def Tr {R} (Λ : Level k R) (φ : C(Λ.H, ℂ)) (γ : Sys k) : Prop :=
  (∃ d, Automorphic.IsChar d φ) ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ∀ j : ℕ, φ (u ^ j) = ps j (γ v)
variable (k)
structure LocalRootRules : Prop where
  ex : ∀ γ : Sys k, IsWeaklyAutomorphic γ → ∀ v, IsLr γ v (lr γ v)
  eq : ∀ (γ : Sys k) v β, IsLr γ v β → lr γ v = β
  congr : ∀ γ δ : Sys k, γ =ᶠ[cofinite] δ → lr γ = lr δ
  add : lr (0 : Sys k) = 0 ∧ ∀ γ δ : Sys k, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → lr (γ + δ) = lr γ + lr δ
  sat : ∀ (Y : RealIsobaricSum k) γ, Has Y γ → IsWeaklyAutomorphic γ ∧ ∀ v a, Y.HasIsobaricSatakeParameters v a → lr γ v = a
  full : ∀ γ : Sys k, IsWeaklyAutomorphic γ → ∃ Y, Has Y γ ∧ ∀ v, (lr γ v).card ≤ Y.rank ∧ ((lr γ v).card = Y.rank → (∀ z ∈ lr γ v, ‖z‖ = 1) → Y.HasIsobaricSatakeParameters v (lr γ v))
def LrTw : Prop := ∀ (γ : Sys k) e, IsWeaklyAutomorphic γ → Chr e → lr (tw γ e) = tw (lr γ) e
def LrInd : Prop := ∀ γ : Sys k, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (inductionToRat γ) ∧ lr (inductionToRat γ) = inductionToRat (lr γ)
def LiftsX : Prop := ∀ (s : ℕ) (f : Fin s → Form k), (∀ i, Eigen (f i)) → ∀ (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m),
  ∃ Y : RealIsobaricSum k, Y.rank = m ∧ Y.Unitary ∧ ∀ v, LiftAt f r Y v
end

def Refl (p : ℕ) (L : ℂ → ℂ) (d : ℂ → ℤ) : Prop := Meromorphic L ∧ ∀ s : ℂ, s.re < 1 / 2 → ∀ᶠ m : ℤ in cofinite,
  ∃ b : ℤ, HasOrder L (point p s m) (b + d ((p : ℂ) ^ s)) ∧ HasOrder L (point p (1 - conj s) m) b
def IsLogDerivTerms (b : Nat.Primes → ℕ+ → ℂ) : Prop := ∃ (A B : Nat.Primes → Multiset ℂ) (L : ℂ → ℂ) (T : ℝ), (∀ p, ∀ z ∈ A p + B p, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
  (∀ p (j : ℕ+), b p j = ps j (A p) - ps j (B p)) ∧ Meromorphic L ∧ (∀ s : ℂ, s.re ≠ 1 / 2 → T < |s.im| → HasOrder L s 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => eulerFactorPolynomial (B p) (((p : ℕ) : ℂ) ^ (-s)) / eulerFactorPolynomial (A p) (((p : ℕ) : ℂ) ^ (-s))) (L s)
structure Slices (H : Type) [Group H] [TopologicalSpace H] where
  T : ℕ+ → Set H
  E : ℕ+ → C(H, ℂ) →ₗ[ℂ] ℂ
  pow : ∀ (j m : ℕ+), ∀ u ∈ T j, u ^ (m : ℕ) ∈ T (j * m)
  zero : ∀ j (φ : C(H, ℂ)), (∀ u ∈ T j, φ u = 0) → E j φ = 0
  faith : ∀ j (φ : C(H, ℂ)), E j (φ * star φ) = 0 → ∀ u ∈ T j, φ u = 0

section
variable {K : Type} [Field K] [NumberField K] {R : Sys K → Prop} (Λ : Level K R)
def Sliced (X : Nat.Primes → Slices Λ.H) : Prop := ∀ φ γ, Tr Λ φ γ → IsLogDerivTerms (fun p j => (X p).E j φ) ∧ ∀ᶠ p in cofinite, ∀ j : ℕ+, (X p).E j φ = sm γ p j
def Gives (v : Pl K) (X : Slices Λ.H) : Prop := ∀ φ γ, Tr Λ φ γ → IsWeaklyAutomorphic γ → ∀ j : ℕ+, X.E j φ = ps j (lr γ v)
structure TraceSystemRules : Prop where
  one : Tr Λ 1 (ch 1)
  mul : ∀ φ ψ γ δ, Tr Λ φ γ → Tr Λ ψ δ → Tr Λ (φ * ψ) fun v => ten (γ v) (δ v)
  star : ∀ φ γ, Tr Λ φ γ → Tr Λ (star φ) (cj γ)
  par : ∀ d (ρ : Param Λ.H d) (γ : Sys K), (∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v) → ∃ φ, Tr Λ φ γ ∧ ∀ u, φ u = (ρ u).val.trace
  chr : ∀ e, R (ch e) → ∃ χ, Tr Λ χ (ch e) ∧ χ 1 = 1 ∧ ∀ u u', χ (u * u') = χ u * χ u'
end
structure FrameX : Type 1 extends Frame3 where
  slices : ∀ (E : Type) [Field E] [NumberField E], ∃ X, Sliced (level E) X

def St_lr : Prop := ∀ (k : Type) [Field k] [NumberField k], Main.Unramified k → LocalRootRules k
def InverseRootsTwistInduction : Prop := ∀ (K : Type) [Field K] [NumberField K], (∀ (γ : Sys K) p (j : ℕ+), sm (inductionToRat γ) p j = sm γ p j) ∧
  (LocalRootRules K → LrTw K ∧ (LocalRootRules ℚ → WeakInduction ℚ K → LrInd K))
def St_refl : Prop := ∀ [AdeleTopologyProperties ℚ] (f : Form ℚ) S a (p : Nat.Primes), ∀ v ∈ S, ∀ o, Par f S a → q v = (p : ℕ) → HasRationalZetaIntegral v f o →
  ∃ L, IsEuler S (fun u => eulerFactorPolynomial (a u)) L ∧ Refl p L o
def Cmp : Prop := ∀ (γ : Sys ℚ) b, IsWeaklyAutomorphic γ → IsLogDerivTerms b → (∀ᶠ p in cofinite, ∀ j : ℕ+, b p j = sm γ p j) → ∀ p (j : ℕ+), b p j = sm (lr γ) p j
def St_cmp : Prop := St_refl → LocalRootRules ℚ → Cmp
def St_tr : Prop := ∀ (K : Type) [Field K] [NumberField K] R (Λ : Level K R), TraceSystemRules Λ
def St_place : Prop := InverseRootsTwistInduction → St_tr → Cmp → ∀ (K : Type) [Field K] [NumberField K] R (Λ : Level K R) X, Sliced Λ X → LocalRootRules K → LrInd K →
  (∀ e, Chr e → R (ch e)) → ∀ v, ∃ X', Gives Λ v X'
def Const : Prop := ∀ (K : Type) [Field K] [NumberField K] R (Λ : Level K R) v X, Gives Λ v X → LocalRootRules K → Main.Products K →
  ∀ (f : Form K) (γ : Sys K) φ a, (∀ᶠ w in cofinite, Sat w f.φ (γ w)) → Tr Λ φ γ → Sat v f.φ a → ∀ j : ℕ+, ∀ u ∈ X.T j, φ u = ps j a
def St_const : Prop := St_tr → Const
def St_lifts : Prop := St_tr → Const → ∀ (K : Type) [Field K] [NumberField K] R (Λ : Level K R), (∀ v, ∃ X, Gives Λ v X) → LocalRootRules K → Main.Everywhere K →
  (∀ S c, IsUnimodularCuspidalOff S c → R c) → FunctorialLifts₂.Aut K → LiftsX K

def ExactUnramifiedLifts : Prop := ∀ (F : FrameX) (K : Type) [Field K] [NumberField K], Main.Everywhere K → WeakInduction ℚ K → (∀ S c, IsUnimodularCuspidalOff S c → F.RepK K c) → FunctorialLifts₂.Aut K → LiftsX K

end GeneralLinearForms.Local
