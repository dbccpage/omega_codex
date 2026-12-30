import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Statement

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry rA)

section
variable {M : Type} [Monoid M] (σ : M → M)
def nrm (y : M) : ℕ → M
  | 0 => 1
  | r + 1 => y * σ (nrm y r)
end
def MatchAt {G' : Type} [Group G'] (σ : G' →* G') (r : ℕ) (H : Subgroup G') (C : Set G') (a f f' : G' → ℝ) (γ : G') : Prop :=
  ((∀ x ∈ H, f (x⁻¹ * γ * x) = 0) ∧ ∀ y, IsConj γ (nrm σ y r) → f' y = 0) ∨
  ∃ p, Commute p γ ∧ nrm σ p r = γ ∧ (∀ x ∈ H, ∀ c ∈ C, f' ((x * c)⁻¹ * p * σ (x * c)) = a c * f (x⁻¹ * γ * x)) ∧
    ∀ g, f' (g⁻¹ * p * σ g) ≠ 0 → ∃ x ∈ H, ∃ c ∈ C, g = x * c
def Cyc {R : Type} [CommRing R] (σ : R →+* R) (m r : ℕ) : Prop := 0 < r ∧ σ ^ r = 1 ∧ ∃ (J : ℕ) (θ : R),
  {I : Ideal R | I.IsMaximal}.encard ≤ J ∧ IsUnit ((J * m * r).factorial : R) ∧ ∀ j, 0 < j → j < r → IsUnit (θ - (σ ^ j) θ)
def MatrixHilbertNinety : Prop := ∀ (R : Type) [CommRing R] (σ : R →+* R) (m r : ℕ) (s : Matrix (Fin m) (Fin m) R), Cyc σ m r → nrm σ.mapMatrix s r = 1 →
  ∃ y ∈ Submodule.span R (Set.range (nrm σ.mapMatrix s)), IsUnit y ∧ s * σ.mapMatrix y = y
def St_units : Prop := ∀ (R : Type) [CommRing R] [Finite R] (σ : R →+* R) (m r : ℕ) (γ : Matrix (Fin m) (Fin m) R), Cyc σ m r → IsUnit γ →
  σ.mapMatrix γ = γ → ∃ p ∈ Algebra.adjoin R {γ}, nrm σ.mapMatrix p r = γ
def St_root : Prop := ∀ (A : Type) [NormedRing A] (r : ℕ), IsUnit (r : A) → ∃ U ∈ 𝓝 (1 : A), ∀ t ∈ U, ∀ t' ∈ U, ∀ g, t ^ r * g = g * t' ^ r → t * g = g * t'
def St_contract : Prop := ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D X : ℕ → Module.End ℂ V) (w : V),
  (∀ j, (D j).IsSymmetric ∧ (∀ x, ‖D j x‖ ≤ ‖x‖) ∧ ∀ i, Commute (D i) (D j)) → (∀ n, X n = ((List.range n).map D).prod ^ (2 * n)) →
  CauchySeq (X · w) ∧ (∀ j, Tendsto (fun n => ‖X n w‖ ^ 2 - ‖D j (X n w)‖ ^ 2) atTop (𝓝 0)) ∧
    ∀ φ n, (∀ j, D j φ = φ) → ‖⟪φ, w⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2 * (⟪w, X n w⟫_ℂ).re

section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
def Splits (v : Pl k) : Prop := ∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1
def Eta (u : Pl k) : Prop := ∃ η : (Ad k)ˣ →* ℂ, IsChar η ∧ IsUnramifiedWithValueAt η u 1 ∧ ∀ᶠ v in cofinite, ∃ e, IsUnramifiedWithValueAt η v e ∧
  ∑ i ∈ Finset.range (Module.finrank k K), e ^ i = if Splits K v then (Module.finrank k K : ℂ) else 0
def TestAt (m ℓ : ℕ) (u : Pl k) (α : Pl k → Fin m → ℂ) : Prop := ∃ φ : G k m → ℂ, Arcs.InClass α φ ∧ φ ≠ 0 ∧ (∀ z g, φ (blockScalarDiagonal m z * g) = φ g) ∧
  (∃ δ ϖ : (u.adicCompletion k)ˣ, (ℓ : 𝓞 k) ∉ u.asIdeal ∧ HasAddCharConductorMaximalIdeal u δ ∧ Unif u ϖ ∧ Eqv u δ ϖ φ) ∧
  ∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ ∧ ∀ i, eP v (finitePlaceEmbedding v) i φ = 0
end
def St_twisted : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] [IsCyclic Gal(K/k)] [IsTotallyComplex K],
  IsTotallyReal k ∨ IsTotallyComplex k → ∀ m ≥ 2, ∀ ℓ (u : Pl k) α, TestAt m ℓ u α → Splits K u → (∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → Splits K v) → Eta K u →
  ∃ (u' : Pl K) (α' : _), u'.under (𝓞 k) = u ∧ TestAt m ℓ u' α' ∧ ∀ᶠ w : Pl K in cofinite, Splits K (w.under (𝓞 k)) → α' w = α (w.under (𝓞 k))

def sysOf {k : Type} [Field k] [NumberField k] {m : ℕ} (α : Pl k → Fin m → ℂ) : Sys k := fun v => Finset.univ.val.map (α v)
def AutomorphyOverRat : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ
def TestFormsTheorem : Prop := ∀ m ≥ 3, {ℓ : ℕ | ℓ.Prime ∧ ℓ % 4 = 1 ∧
  (∀ α : Pl ℚ → Fin m → ℂ, JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m ℓ α → SteinbergForms.Statement.IsIrreducibleCover (sysOf α) ∧ HasMeanInnerProduct (tr (res GaussianRationalField (sysOf α))) (tr (res GaussianRationalField (sysOf α))) 1) ∧
  ∀ α : Pl GaussianRationalField → Fin m → ℂ, JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m ℓ α → ∃ Y : RealIsobaricSum ℚ, Local.Has Y (inductionToRat (sysOf α)) ∧ ∀ i, m ≤ (Y.f i).n}.Infinite
def St_rank : Prop := ∀ (K : Type) [Field K] [NumberField K] (R : Sys K → Prop) (_ : Level K R) (ρ : Sys K) (x : Pl K → ℂ) (m : ℕ) (N : ℝ),
  (∀ α β, R α → R β → ∃ n : ℕ, HasMeanInnerProduct (tr α) (tr β) n) → R ρ → HasMeanInnerProduct (tr ρ) (tr ρ) 1 → (∀ᶠ v in cofinite, (ρ v).card = m ∧ ‖x v‖ ≤ N) →
  (∀ α, R α → ∃ n : ℕ, HasMeanInnerProduct x (tr α) n) → ¬ HasMeanInnerProduct x (tr ρ) 0 → m ≤ N

def Mirrored (P : Multiset CharacterEntry) : Prop := P.map (fun x => (x.1, -conj x.2)) = P ∧ ∀ x ∈ P, |x.2.re| ≤ 1 / 2
def St_count : Prop := ∀ (P Q : Multiset CharacterEntry) (x : CharacterEntry), Mirrored P → Mirrored Q → P.map (rA ℂ) = Q.map (rA ℂ) → 0 < x.2.re → x.2.re < 1 / 2 → P.count x = Q.count x
def St_moves : Prop := WeakBaseChange ℚ GaussianRationalField ∧ WeakInduction ℚ GaussianRationalField ∧ WPr ℚ
def St_inf : Prop := AutomorphyOverRat → St_moves → HalfIntegralAtInfinity ℚ ∧ HalfIntegralAtInfinity GaussianRationalField
def St_core : Prop := AutomorphyOverRat → St_moves → HalfIntegralAtInfinity GaussianRationalField → Link.A.Geo → Descent.Core

end GeneralLinearForms.NoTransfers
