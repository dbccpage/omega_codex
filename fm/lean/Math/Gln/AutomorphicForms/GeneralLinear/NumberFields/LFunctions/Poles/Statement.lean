import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.Statement

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean InHalfPlane fixed primesNormLe)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Link.ST (UnitaryGroupProduct₂ LawIn SatoTate)

variable {K : Type} [Field K] [NumberField K]

def expImaginary (u y : ℝ) : ℂ := Complex.exp ((u * y : ℝ) * I)
def lg (v : Pl K) : ℝ := Real.log v.asIdeal.absNorm

def PrimeSum (a : Pl K → ℂ) (T : Multiset ℝ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ primesNormLe K x, a v * lg v) - (T.map fun u : ℝ => x * expImaginary u (Real.log x) / (1 + u * I)).sum) =O[atTop] fun x => √x * Real.log x ^ 2

structure Partial (γ : Sys K) (T : Multiset ℝ) : Prop where
  primes : PrimeSum (fun v => (γ v).sum) T
  bounded : ∀ᶠ v in cofinite, ∀ z ∈ γ v, ‖z‖ = 1
  order (S : Finset (Pl K)) : (∀ v ∉ S, ∀ z ∈ γ v, ‖z‖ ≤ 1) → ∃ f, InHalfPlane S γ f ∧ ∀ u : ℝ, meromorphicOrderAt f (1 + u * I) = (-(T.count u : ℤ) : ℤ)

def Complete (γ : Sys K) (T : Multiset ℝ) : Prop := Partial γ T ∧ IsWeaklyAutomorphic γ ∧ ∃ L, ExactTransfers.HasIsobaricInfinitesimalCharacter₂ γ L ∧ Whole γ (∑ τ, L τ) T

def weight {C : Type} [Group C] {m : ℕ} (r : C → unitaryGroup (Fin m) ℂ) (G : Subgroup C) (z : ℝ → C) (u : ℝ) : ℕ :=
  Set.finrank ℂ {x : Fin m → ℂ | (∀ g ∈ G, (r g).1 *ᵥ x = x) ∧ ∀ y, (r (z y)).1 *ᵥ x = expImaginary u y • x}

def OnePole (a b : Sys K) (T : Multiset ℝ) : Prop := T.card ≤ 1 ∧ ∀ u, u ∈ T ↔ ∀ᶠ v in cofinite, b v = (a v).map (conj · * expImaginary u (lg v))

structure Rules (A C : Sys K → Prop) (P : Sys K → Multiset ℝ → Prop) : Prop where
  cusp : ∀ a, C a → A a
  ex : ∀ γ, A γ → ∃! T, P γ T
  group (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) : (∀ i, C (α i) ∧ ∀ᶠ v in cofinite, (α i v).card = n i) → SatoTate n α
  lifts (J : Type) [Fintype J] (n : J → ℕ) (α : J → Sys K) (t : J → ℝ) (G : Subgroup (UnitaryGroupProduct₂ n)) : (∀ i, A (α i)) → LawIn n (fun i => ST.tw (α i) (t i)) G →
    ∃ z : ℝ → UnitaryGroupProduct₂ n, (∀ y i, (z y i).1 = expImaginary (t i) y • 1) ∧ ∀ (m : ℕ) (r : Rep (UnitaryGroupProduct₂ n) m) (U : Pl K → UnitaryGroupProduct₂ n), (∀ᶠ v in cofinite, ∀ i, (U v i).1.charpoly.roots = α i v) →
      ∃ T, P (fun v => (r (U v)).1.charpoly.roots) T ∧ (∀ u, T.count u = weight r G z u) ∧
        (t = 0 ∨ ModelCorollaries.Statement.IsIrreducible (fun g => (r g).1) → ∃ u, (t = 0 → u = 0) ∧ T = Multiset.replicate (fixed fun g : G => (r g).1) u)
  pairs : ∀ a b, C a → C b → ∃ T, P (fun v => ten (a v) (b v)) T ∧ OnePole a b T
  squares : ∀ a (ψ : Pl K → ℂ), C a → A (fun v => {ψ v}) → ∃ T T', P (SatakeSystemBackground.tw (fun v => LanglandsGroupTheory.Statement.symmetric 2 (a v)) ψ) T ∧
    P (SatakeSystemBackground.tw (fun v => LanglandsGroupTheory.Statement.exterior 2 (a v)) ψ) T' ∧ OnePole a (SatakeSystemBackground.tw a ψ) (T + T')
  adjoint : ∀ a, C a → P (fun v => (ten (a v) (SatakeSystemBackground.cj a v)).erase 1) 0

def Free : Prop := ∀ (K : Type) [Field K] [NumberField K] (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  Rules (K := K) (LanglandsGroupTheory.Represents Θ) (fun a => ∃ f : RankTwoForms.Statement.Eigenform K, a = FiniteCoverTheory.Statement.satake f) Partial

def Galois : Prop := ∀ (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Twisted.Datum K N),
  ∃ (G : Subgroup D.L) (z : ℝ → D.L) (g : Pl K → G), (∀ y y', z (y + y') = z y * z y') ∧ (∀ y, ∀ h ∈ G, Commute (z y) h) ∧
    ∀ (m : ℕ) (r : D.L →* Twisted.UnitaryMatrixGroup₂ m), Twisted.IsContinuousOnDual r → HasSharpMean (fun v => (r (g v)).1.trace) (fixed fun h : G => (r h).1) ∧
      ∀ Y γ, Has Y γ → D.SatLift r Y → (∀ᶠ v in cofinite, (r (z (lg v) * g v)).1.charpoly.roots = γ v) ∧ ∃ T, Complete γ T ∧ ∀ u, T.count u = weight r G z u

def End : Prop := Free ∧ (AdelicTransferComparison.Transfers → Galois ∧ ∀ (K : Type) [Field K] [NumberField K], Rules (K := K) IsWeaklyAutomorphic (fun a => ∃ (f : Form K) (S : Finset (Pl K)), Par f S a) Complete)

end GeneralLinearForms.Link.LFunctionPoles₂
