import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal ringEquivComplexOfIsComplex)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial ten qs EntireOrd)
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section
namespace GeneralLinearForms.MainStatements₂

abbrev ComplexUnitaryGroup₂ (d : ℕ) : Type := unitaryGroup (Fin d) ℂ
abbrev UnitaryRep (Γ : Type) [Group Γ] [TopologicalSpace Γ] (d : ℕ) : Type := Γ →ₜ* ComplexUnitaryGroup₂ d
def unitaryMatrixEigenvalues {d : ℕ} (U : ComplexUnitaryGroup₂ d) : Multiset ℂ := U.val.charpoly.roots
def powerSum (j : ℕ) (a : Multiset ℂ) : ℂ := (a.map (· ^ j)).sum
def monic (a : Multiset ℂ) : Polynomial ℂ := (a.map fun z => Polynomial.X - Polynomial.C z).prod
def exterior (k : ℕ) (a : Multiset ℂ) : Multiset ℂ := (a.powersetCard k).map Multiset.prod
def symmetric (k : ℕ) (a : Multiset ℂ) : Multiset ℂ := (Finset.univ : Finset (Sym a k)).val.map fun s => (s.1.map fun z : a => (z : ℂ)).prod
def expImaginaryMul₂ (u y : ℝ) : ℂ := exp ((u * y : ℝ) * I)

section
variable {Γ k : Type} [Field k] {d : ℕ} (ρ : Γ → Matrix (Fin d) (Fin d) k)
def Stable (V : Submodule k (Fin d → k)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V
def Simple : Prop := 0 < d ∧ ∀ V, Stable ρ V → V = ⊥ ∨ V = ⊤
def Semisimple : Prop := ∀ V, Stable ρ V → ∃ W, Stable ρ W ∧ IsCompl V W
def fixedDim : ℕ := Set.finrank k {x : Fin d → k | ∀ g, ρ g *ᵥ x = x}
end

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def IsInvariant (μ : Measure (G K n ⧸ RationalTimesCentre K n)) : Prop := IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) _ μ
def translates {Γ : Type} (j : Γ → G K n) (φ : G K n → ℂ) : Submodule ℂ (G K n → ℂ) := Submodule.span ℂ (Set.range fun h g => φ (g * j h))
def generated (φ : G K n → ℂ) : Set (G K n → ℂ) := {ψ | IsCuspForm ψ ∧
  (∀ z (c : ℂ), (∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) → ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) ∧
  ∀ μ : Measure (G K n ⧸ RationalTimesCentre K n), IsInvariant μ → ∀ δ > (0 : ℝ), ∃ w ∈ translates id φ, ∫ y, ‖w y.out⁻¹ - ψ y.out⁻¹‖ ^ 2 ∂μ < δ}
def IsEigen (φ : G K n → ℂ) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v φ a
def FiniteLevel (φ : G K n → ℂ) : Prop := ∀ᶠ y : G K n in 𝓝 1, (∀ a b, ((y.val - 1) a b).1 = 0) → ∀ g, φ (g * y) = φ g

variable (K) in
structure CuspidalRep where
  n : ℕ
  pos : 0 < n
  vectors : Set (G K n → ℂ)
  nonempty : vectors.Nonempty
  generates : ∀ φ ∈ vectors, generated φ = vectors
def CuspidalRep.forms (π : CuspidalRep K) : Set (G K π.n → ℂ) := {φ ∈ π.vectors | IsEigen φ ∧ FiniteLevel φ}

def standardAdelicAdditiveCharacter (x : Ad K) : ℂ := if h : ∃ ξ : K, ∀ v : Pl K, ‖(x - algebraMap K (Ad K) ξ).2 v‖ ≤ 1 then
  exp (2 * Real.pi * I * Algebra.trace ℝ (mixedEmbedding.mixedSpace K) (InfiniteAdeleRing.ringEquiv_mixedSpace K (x - algebraMap K (Ad K) h.choose).1)) else 1

section
variable (v : Pl K)
local instance borelLocal : MeasurableSpace (v.adicCompletion K) := borel _
abbrev GeneralLinearAtPlace (n : ℕ) : Type := GL (Fin n) (v.adicCompletion K)
abbrev LocalMatrix (n : ℕ) : Type := Fin n → Fin n → v.adicCompletion K
def psiAt (x : v.adicCompletion K) : ℂ := standardAdelicAdditiveCharacter (K := K) (0, RestrictedProduct.single (fun w : Pl K => w.adicCompletionIntegers K) v x)
def radius : ℝ := sSup (norm '' {y : v.adicCompletion K | ∀ x, ‖x‖ ≤ 1 → psiAt v (y * x) = 1})
def laurent : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ (Set.range fun (j : ℤ) (s : ℂ) => qs v s ^ j)
def HasLevel (l : ℕ) (φ : G K n → ℂ) : Prop :=
  ∀ k ∈ KO v n, (∀ a b : Fin n, a.val + 1 = n → ‖(k.val - 1) a b‖ ≤ (q v)⁻¹ ^ l) → ∀ g, φ (g * finitePlaceEmbedding v k) = φ g
variable {v}
def IsTest (Φ : LocalMatrix v n → ℂ) : Prop := IsLocallyConstant Φ ∧ HasCompactSupport Φ
def onMatrices (μ : Measure (v.adicCompletion K)) (n : ℕ) : Measure (LocalMatrix v n) := Measure.pi fun _ => Measure.pi fun _ => μ
def transform (μ : Measure (v.adicCompletion K)) (Φ : LocalMatrix v n → ℂ) (y : LocalMatrix v n) : ℂ := ∫ x, Φ x * psiAt v (of x * of y).trace ∂onMatrices μ n
def integrand (Φ : LocalMatrix v n → ℂ) (c : GeneralLinearAtPlace v n → ℂ) (s : ℂ) (x : LocalMatrix v n) : ℂ :=
  (if h : IsUnit (of x) then c h.unit else 0) * Φ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)
def IsQuotient (μ : Measure (v.adicCompletion K)) (β : Multiset ℂ) (Φ : LocalMatrix v n → ℂ) (c : GeneralLinearAtPlace v n → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re → Integrable (integrand Φ c s) (onMatrices μ n) ∧ F s = eulerFactorPolynomial β (qs v s) * ∫ x, integrand Φ c s x ∂onMatrices μ n
def IsLFactor (β : Multiset ℂ) (C : Set (GeneralLinearAtPlace v n → ℂ)) : Prop := (0 : ℂ) ∉ β ∧ ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure],
  (∀ Φ, IsTest Φ → ∀ c ∈ C, ∃ F, IsQuotient μ β Φ c F) ∧ Submodule.span ℂ {F | ∃ Φ, IsTest Φ ∧ ∃ c ∈ C, IsQuotient μ β Φ c F} = laurent v
def IsEpsilon (β : Multiset ℂ) (a : ℤ) (w : ℂ) (C : Set (GeneralLinearAtPlace v n → ℂ)) : Prop := ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure],
  ∀ Φ, IsTest Φ → ∀ c ∈ C, ∃ F F', IsQuotient μ β Φ c F ∧ IsQuotient μ (β.map conj) (transform μ Φ) (fun h => c h⁻¹) F' ∧ ∀ s : ℂ,
    F' (1 - s) = ((μ.real {x | ‖x‖ ≤ 1} * √(radius v)) ^ (n * n) : ℝ) * w * ((q v ^ a * radius v ^ n : ℝ) : ℂ) ^ (1 / 2 - s) * F s
end

namespace CuspidalRep
variable (π : CuspidalRep K) (v : Pl K)
structure Component : Type 1 where
  V : Type
  [group : AddCommGroup V]
  [isModule : Module ℂ V]
  σ : Representation ℂ (GeneralLinearAtPlace v π.n) V
  irreducible : σ.IsIrreducible
  i : V →ₗ[ℂ] G K π.n → ℂ
  comm : ∀ h x g, i (σ h x) g = i x (g * finitePlaceEmbedding v h)
  mem : ∀ x, x ≠ 0 → i x ∈ π.forms
attribute [instance] Component.group Component.isModule
variable {π v} in
def Component.coefficients (c : π.Component v) : Set (GeneralLinearAtPlace v π.n → ℂ) :=
  {f | ∃ (x : c.V) (l : Module.Dual ℂ c.V), IsOpen {h | c.σ.dual h l = l} ∧ f = fun h => l (c.σ h x)}
def roots : Multiset ℂ := Classical.epsilon fun β => ∀ c : π.Component v, IsLFactor β c.coefficients
def conductor : ℕ := sInf {l | ∃ φ ∈ π.forms, HasLevel v l φ}
def rootNumber : ℂ := Classical.epsilon fun w => ∀ c : π.Component v, IsEpsilon (π.roots v) (π.conductor v) w c.coefficients
def exponents (τ : K →+* ℂ) : Multiset ℂ := Classical.epsilon fun l => ∃ φ ∈ π.forms, RamanujanSelberg.HasInfinitesimalCharacter τ φ l

structure Invariants : Prop where
  component (v : Pl K) : Nonempty (π.Component v) ∧ ∀ c c' : π.Component v, Nonempty (c.σ.Equiv c'.σ)
  admissible (v : Pl K) (c : π.Component v) : (∀ x, IsOpen {h | c.σ h x = x}) ∧
    (∀ U : OpenSubgroup (GeneralLinearAtPlace v π.n), FiniteDimensional ℂ (Submodule.span ℂ {x | ∀ h ∈ U, c.σ h x = x})) ∧
    ∃ b : InnerProductSpace.Core ℂ c.V, ∀ h x y, b.inner (c.σ h x) (c.σ h y) = b.inner x y
  factor (v : Pl K) (c : π.Component v) (β) : (IsLFactor β c.coefficients ↔ β = π.roots v) ∧
    (IsLFactor β {f : GeneralLinearAtPlace v π.n → ℂ | (fun h => f h⁻¹) ∈ c.coefficients} ↔ β = (π.roots v).map conj)
  epsilon (v : Pl K) (c : π.Component v) (a : ℤ) (w : ℂ) : IsEpsilon (π.roots v) a w c.coefficients ↔ a = π.conductor v ∧ w = π.rootNumber v
  unramified : ∀ᶠ v in cofinite, π.conductor v = 0 ∧ π.rootNumber v = 1
  satake (v : Pl K) (a) : (∃ φ ∈ π.forms, Sat v φ a) ↔ π.conductor v = 0 ∧ π.roots v = a
  infinite (τ l) : (∃ φ ∈ π.forms, RamanujanSelberg.HasInfinitesimalCharacter τ φ l) ↔ l = π.exponents τ
  newform : ∃ φ ∈ π.forms, ∀ v, HasLevel v (π.conductor v) φ
  oldforms (v : Pl K) (j : ℕ) : ∀ φ ∈ π.forms, HasLevel v (π.conductor v) φ →
    Set.finrank ℂ {ψ | ψ ∈ translates (finitePlaceEmbedding v) φ ∧ HasLevel v (π.conductor v + j) ψ} = (π.n - 1 + j).choose (π.n - 1)
end CuspidalRep

variable (K) in
abbrev Isobaric : Type := Multiset (CuspidalRep K)

namespace Isobaric
variable (P : Isobaric K)
def rank : ℕ := (P.map CuspidalRep.n).sum
def roots (v : Pl K) : Multiset ℂ := P.bind (·.roots v)
def conductor (v : Pl K) : ℕ := (P.map (·.conductor v)).sum
def rootNumber (v : Pl K) : ℂ := (P.map (·.rootNumber v)).prod
def exponents (τ : K →+* ℂ) : Multiset ℂ := P.bind (·.exponents τ)
def isobaricPoleOrder (u : ℝ) : ℕ := P.countP fun π => ∀ᶠ v in cofinite, π.roots v = {expImaginaryMul₂ u (Real.log (q v))}
end Isobaric
def Satake (P : Isobaric K) (v : Pl K) (a : Multiset ℂ) : Prop := P.conductor v = 0 ∧ P.roots v = a

variable (K) in
structure Foundations : Prop where
  measure (n : ℕ) : 0 < n → ∃! μ : Measure (G K n ⧸ RationalTimesCentre K n), IsInvariant μ
  eigenforms (f : Form K) : f.φ ∈ generated f.φ ∧ (∃ ψ ∈ generated f.φ, IsEigen ψ) ∧ (IsEigen f.φ → ∀ ψ ∈ generated f.φ, generated ψ = generated f.φ)
  hilbert (π : CuspidalRep K) (μ : Measure (G K π.n ⧸ RationalTimesCentre K π.n)) : IsInvariant μ → ∀ φ ∈ π.vectors,
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G K π.n →* H ≃ₗᵢ[ℂ] H) (ξ : H),
      (∀ η, Continuous fun g => U g η) ∧ (∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ η ∈ W, U g η ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∀ g, ⟪ξ, U g ξ⟫_ℂ = ∫ y, φ (y.out⁻¹ * g) * star (φ y.out⁻¹) ∂μ
  invariants (π : CuspidalRep K) : π.Invariants
  unique (P Q : Isobaric K) : P.roots =ᶠ[cofinite] Q.roots → P = Q

structure Ramanujan (π : CuspidalRep K) : Prop where
  tempered : ∀ φ ∈ π.vectors, (∀ v, HasAlmostSquareIntegrableCoefficient (finitePlaceEmbedding v) φ) ∧
    (∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) φ) ∧ ∀ w hw, HasAlmostSquareIntegrableCoefficient (infinitePlaceEmbedding w (ringEquivComplexOfIsComplex hw)) φ
  unramified (v) : π.conductor v = 0 → ∀ z ∈ π.roots v, ‖z‖ = 1
  finite (v) : ∀ z ∈ π.roots v, ∃ k : ℕ, ‖z‖ = q v ^ (-(k : ℝ) / 2)
  infinite (τ) : ∀ z ∈ π.exponents τ, ∃ k : ℤ, 2 * z.re = k

def ofRoots (a : Pl K → Multiset ℂ) : Isobaric K := Classical.epsilon fun P : Isobaric K => P.roots =ᶠ[cofinite] a
variable (K) in
def one : Isobaric K := ofRoots fun _ => {1}
def dual (P : Isobaric K) : Isobaric K := ofRoots fun v => (P.roots v).map conj
def tensor (P Q : Isobaric K) : Isobaric K := ofRoots fun v => ten (P.roots v) (Q.roots v)
def symPow (k : ℕ) (π : CuspidalRep K) : Isobaric K := ofRoots fun v => symmetric k (π.roots v)
def altPow (k : ℕ) (π : CuspidalRep K) : Isobaric K := ofRoots fun v => exterior k (π.roots v)
def tensorDual₂ (π : CuspidalRep K) : Isobaric K := tensor {π} (dual {π})
abbrev Compact {s : ℕ} (π : Fin s → CuspidalRep K) : Type := ∀ i, ComplexUnitaryGroup₂ (π i).n
def IsLift {s m : ℕ} (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P : Isobaric K) : Prop :=
  ∀ v (U : Compact π), (∀ i, Satake {π i} v (unitaryMatrixEigenvalues (U i))) → Satake P v (unitaryMatrixEigenvalues (r U))

variable (K) in
structure Lifts : Prop where
  lift (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) : ∃! P, IsLift π r P
  of_one (v) : Satake (one K) v {1}
  of_dual (P : Isobaric K) (v a) : Satake P v a → Satake (dual P) v (a.map conj)
  of_tensor (P Q : Isobaric K) (v a b) : Satake P v a → Satake Q v b → Satake (tensor P Q) v (ten a b)
  of_powers (π : CuspidalRep K) (k v a) : Satake {π} v a → Satake (symPow k π) v (symmetric k a) ∧ Satake (altPow k π) v (exterior k a)

section
variable (K) (E : Type) [Field E] [NumberField E] [Algebra K E]
variable {K} in
def baseChange (P : Isobaric K) : Isobaric E := ofRoots fun w => (P.roots (w.under (𝓞 K))).map (· ^ w.asIdeal.inertiaDeg (𝓞 K))
variable {E} in
def inducedRoots (P : Isobaric E) (v : Pl K) : Multiset ℂ :=
  ∑ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v}, (P.roots w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))
variable {E} in
def induce (P : Isobaric E) : Isobaric K := ofRoots (inducedRoots K P)
variable {K E} in
def UnramifiedOver (P : Isobaric E) (v : Pl K) : Prop := ∀ w : Pl E, w.under (𝓞 K) = v → w.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ P.conductor w = 0

structure Extension : Prop where
  of_baseChange (P : Isobaric K) (w : Pl E) (a) : Satake P (w.under (𝓞 K)) a → Satake (baseChange E P) w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)))
  of_induce (P : Isobaric E) (v : Pl K) : UnramifiedOver P v → Satake (induce K P) v (inducedRoots K P v)
  tensorInduction (P : Isobaric E) : ∃ Q : Isobaric K, Q.rank = P.rank ^ Module.finrank K E ∧ ∀ v, UnramifiedOver P v → Q.conductor v = 0 ∧ ∀ j : ℕ,
    powerSum j (Q.roots v) = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v},
      powerSum (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (P.roots w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))
  asai (P : Isobaric E) (s : ℂ) : Module.finrank K E = 2 → s = 1 ∨ s = -1 → ∃ Q : Isobaric K, Q.rank = P.rank ^ 2 ∧ ∀ w a, Satake P w a →
    (∀ (w' : Pl E) a', w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → Satake P w' a' → Satake Q (w.under (𝓞 K)) (ten a a')) ∧
    (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Satake Q (w.under (𝓞 K)) (a.map (s * ·) + (exterior 2 a).bind (Polynomial.nthRoots 2))) ∧
    (w.asIdeal.ramificationIdx (𝓞 K) = 2 → Q.roots (w.under (𝓞 K)) = exterior 2 a + if s = 1 then a.map (· ^ 2) else 0)
  cuspidal (π : CuspidalRep K) : (baseChange E {π}).card = 1 ↔ ∀ α ∈ induce K (one E), α ∈ tensorDual₂ π → {α} = one K
end

def along {E : Type} [Field E] [NumberField E] (x : K →+* E) (P : Isobaric K) : Isobaric E := letI := x.toAlgebra; baseChange E P
variable (K) in
def Mackey : Prop := ∀ (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N] [IsGalois K N], Nonempty (E →ₐ[K] N) →
  ∀ π : CuspidalRep E, (induce K ({π} : Isobaric E)).card = 1 ↔ ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ →
    ∀ α ∈ along x.toRingHom {π}, α ∉ along y.toRingHom {π}
def SelfTwist (P : Isobaric K) : Prop := ∃ η : CuspidalRep K, η.n = 1 ∧ {η} ≠ one K ∧ tensor P {η} = P
def CuspidalRep.HasDistinctExponents (π : CuspidalRep K) : Prop := ∃ τ, ∃ z ∈ π.exponents τ, ∃ w ∈ π.exponents τ, z ≠ w
def CuspidalRep.AdjointCuspidal (π : CuspidalRep K) : Prop := ∃ α : CuspidalRep K, tensorDual₂ π = one K + {α}

structure CuspidalityCriterion (π : CuspidalRep K) : Prop where
  product (π' : CuspidalRep K) : (tensor {π} {π'}).card = 1 ↔ ∀ α ∈ tensorDual₂ π, α ∈ tensorDual₂ π' → {α} = one K
  adjoint : π.AdjointCuspidal ↔ (symPow 2 π).card = 1 ∧ (altPow 2 π).card = 1
  down (j k : ℕ) : j ≤ k → ((symPow k π).card = 1 → (symPow j π).card = 1) ∧ (j + k ≤ π.n → (altPow k π).card = 1 → (altPow j π).card = 1)
  square : π.HasDistinctExponents → ∀ k, 2 ≤ k → ((symPow k π).card = 1 ↔ (symPow 2 π).card = 1)
  scalar : ¬ π.HasDistinctExponents → 2 ≤ π.n → ∀ᶠ k in atTop, (symPow k π).card ≠ 1
  every : π.HasDistinctExponents → π.AdjointCuspidal → ∀ (m : ℕ) (r : UnitaryRep (ComplexUnitaryGroup₂ π.n) m) (P : Isobaric K), Simple (fun U => (r U).val) →
    (∀ᶠ v in cofinite, ∀ U, unitaryMatrixEigenvalues U = π.roots v → unitaryMatrixEigenvalues (r U) = P.roots v) → P.card = 1
  two : π.n = 2 → (∀ k, 1 ≤ k → k ≤ 3 → ((symPow (k + 1) π).card = 1 ↔ (symPow k π).card = 1 ∧ ¬ SelfTwist (symPow k π))) ∧
    ((symPow 5 π).card = 1 ↔ (symPow 4 π).card = 1) ∧ ∀ k, 6 ≤ k → ((symPow k π).card = 1 ↔ ¬ SelfTwist {π} ∧ π.HasDistinctExponents)

def Isobaric.level (P : Isobaric K) : ℝ := |(discr K : ℝ)| ^ P.rank * ∏ᶠ v, q v ^ P.conductor v
def GoesWith (l μ : Multiset ℂ) : Prop := l.map (1 - ·) + l.map (2 - ·) = μ.map (2 - ·) + μ.map fun w => 1 + conj w
structure IsCompletion (P : Isobaric K) (μ : Multiset ℂ) (T : Multiset ℝ) (Λ : ℂ → ℂ) : Prop where
  shifts : GoesWith (∑ τ, P.exponents τ) μ ∧ ∀ m ∈ μ, 0 ≤ m.re
  poles (u : ℝ) : T.count u = P.isobaricPoleOrder u
  euler (s : ℂ) : 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (P.roots v) (qs v s))⁻¹)
    (Λ s * (μ.map fun m => (Gammaℝ (s + m))⁻¹).prod / ((P.level : ℂ) ^ (s / 2) * (T.map fun u : ℝ => (s - u * I) * (s - 1 - u * I)).prod))
  entire : EntireOrd Λ 1
  equation : ∃ k : ℤ, μ.sum.re = k ∧ ∀ s, Λ s = I ^ (k - P.rank * InfinitePlace.nrComplexPlaces K) * (∏ᶠ v, P.rootNumber v) * conj (Λ (1 - conj s))
  zeros (s : ℂ) : Λ s = 0 → s.re = 1 / 2
def PrimeSum (a : Pl K → ℂ) (M : ℝ → ℂ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, a v * Real.log (q v)) - M x) =O[atTop] fun x => √x * Real.log x ^ 2

variable (K) in
structure Riemann : Prop where
  completion (P : Isobaric K) : ∃ μ T Λ, IsCompletion P μ T Λ ∧
    PrimeSum (fun v => (P.roots v).sum) fun x => (T.map fun u : ℝ => x * expImaginaryMul₂ u (Real.log x) / (1 + u * I)).sum
  standard (π : CuspidalRep K) (u : ℝ) : 2 ≤ π.n → Isobaric.isobaricPoleOrder {π} u = 0
  pairs (π π' : CuspidalRep K) (u : ℝ) : (tensor {π} {π'}).isobaricPoleOrder u =
    if ∀ᶠ v in cofinite, π'.roots v = (π.roots v).map (conj · * expImaginaryMul₂ u (Real.log (q v))) then 1 else 0

def Equidistributed {Γ : Type} [Group Γ] [TopologicalSpace Γ] (g : Pl K → Γ) : Prop :=
  (∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : Γ → ℂ), Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) →
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, f (g v)) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 (∫ x, f x ∂μ))) ∧
  ∀ (d : ℕ) (r : Γ →ₜ* GL (Fin d) ℂ), PrimeSum (fun v => (r (g v)).val.trace) fun x => (fixedDim fun y => (r y).val : ℕ) * x

structure SatoTate {s : ℕ} (π : Fin s → CuspidalRep K) (t : Fin s → ℝ) (Γ : Subgroup (Compact π)) : Prop where
  compact : CompactSpace Γ
  twist (i) : (∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, ((π i).roots v).prod ^ m = 1) → t i = 0
  law : ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = ((π i).roots v).map (expImaginaryMul₂ (-t i) (Real.log (q v)) * ·)) ∧ Equidistributed g
  full : (∀ i, (π i).AdjointCuspidal ∧ (π i).HasDistinctExponents) → Pairwise (fun i j => ∃ᶠ v in cofinite, ‖((π i).roots v).sum‖ ≠ ‖((π j).roots v).sum‖) →
    ∀ U : Compact π, (∀ i, (U i).val.det = 1) → U ∈ Γ
  poles (m : ℕ) (r : UnitaryRep (Compact π) m) (P : Isobaric K) (u : ℝ) : IsLift π r P → P.isobaricPoleOrder u = Set.finrank ℂ {x : Fin m → ℂ | (∀ g ∈ Γ, (r g).val *ᵥ x = x) ∧
    ∀ (y : ℝ) (z : Compact π), (∀ i, (z i).val = expImaginaryMul₂ (t i) y • 1) → (r z).val *ᵥ x = expImaginaryMul₂ u y • x}

variable (K) in
structure Artin : Type 1 where
  N : Type
  [field : Field N]
  [numberField : NumberField N]
  [algebra : Algebra K N]
  [galois : IsGalois K N]
  d : ℕ
  ρ : Gal(N/K) →* ComplexUnitaryGroup₂ d
attribute [instance] Artin.field Artin.numberField Artin.algebra Artin.galois

namespace Artin
variable (r : Artin K)
def frobenius (Q : Pl r.N) (j : ℕ) : Finset Gal(r.N/K) :=
  Finset.univ.filter fun σ => ∀ x : 𝓞 r.N, σ • x - x ^ Ideal.absNorm (Q.under (𝓞 K)).asIdeal ^ j ∈ Q.asIdeal
def IsEven : Prop := ∀ σ (ι : r.N →+* ℂ), (∀ z, ι (σ z) = conj (ι z)) → (r.ρ σ).val = 1 ∨ (r.ρ σ).val = -1
structure Gives (P : Isobaric K) : Prop where
  rank : P.rank = r.d
  unramified (Q : Pl r.N) (a) : Satake P (Q.under (𝓞 K)) a ↔ (∀ σ ∈ r.frobenius Q 0, r.ρ σ = 1) ∧ ∀ σ ∈ r.frobenius Q 1, unitaryMatrixEigenvalues (r.ρ σ) = a
  factor (Q : Pl r.N) (j : ℕ) : 0 < j → (r.frobenius Q j).card * powerSum j (P.roots (Q.under (𝓞 K))) = ∑ σ ∈ r.frobenius Q j, (r.ρ σ).val.trace
  infinite (τ) : P.exponents τ = Multiset.replicate r.d 0
  cuspidal : P.card = 1 ↔ Simple fun σ => (r.ρ σ).val
  poles (u : ℝ) : P.isobaricPoleOrder u = if u = 0 then fixedDim fun σ => (r.ρ σ).val else 0
end Artin

section
open GeneralLinearForms.ClassicalForms (IsMaassCuspFormGammaZero LapAt HeckeEigen IsInverseEulerSeries Tm)
def Quarter : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) l φ, IsMaassCuspFormGammaZero (n := 1) χ l φ → LapAt (MonoidHom.id _) φ (1 / 4) →
  ∃ (π : CuspidalRep ℚ) (r : Artin ℚ), π.n = 2 ∧ r.Gives {π} ∧ r.IsEven ∧ ∀ (p : ℕ) (v : Pl ℚ), q v = p → π.conductor v ≤ N.factorization p ∧
    (¬ p ∣ N → (π.roots v).prod = χ p ∧ ∃ c, IsInverseEulerSeries c (π.roots v) ∧ ∀ j x, HeckeEigen χ (p ^ j) φ x → x = c j) ∧
    (p ∣ N → ∀ c, (∀ g, Tm χ p φ g = c * φ g) → c = 0 ∨ c ∈ π.roots v)
def LeastEigenvalue : Prop := ∀ (m N : ℕ) (χ : DirichletCharacter ℂ N) l (φ : GL (Fin (m + 1)) ℝ → ℂ), IsMaassCuspFormGammaZero χ l φ →
  LapAt (MonoidHom.id _) φ ((((m : ℂ) + 1) ^ 3 - (m + 1)) / 24) → ∃ (π : CuspidalRep ℚ) (r : Artin ℚ), π.n = m + 1 ∧ r.Gives {π} ∧
    ∀ (p : ℕ) (v : Pl ℚ), q v = p → ¬ p ∣ N → π.conductor v = 0 ∧ ∀ c : ℕ → ℂ, (∀ j, HeckeEigen χ (p ^ j) φ (c j)) → IsInverseEulerSeries c (π.roots v)
end

abbrev GaloisGroup (F : Type) [Field F] : Type := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F
abbrev GaloisRep (F k : Type) [Field F] [Field k] [TopologicalSpace k] (d : ℕ) : Type := GaloisGroup F →ₜ* GL (Fin d) k
variable (K) in
abbrev Shifted : Type := Multiset (CuspidalRep K × ℝ)
def Shifted.roots (P : Shifted K) (v : Pl K) : Multiset ℂ := P.bind fun y => (y.1.roots v).map fun z : ℂ => z * (q v ^ (-y.2) : ℝ)
def IsLAlgebraic₂ (P : Shifted K) : Prop := ∀ y ∈ P, ∀ τ, ∀ z ∈ y.1.exponents τ, ∃ k : ℤ, z + y.2 = k

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}
def HasPolynomial {k : Type} [Field k] (r : GaloisGroup K → GL (Fin d) k) (v : Pl K) (f : Polynomial k) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup K,
    ((∀ x, σ • x - x ∈ 𝔓) → r σ = 1) ∧ ((∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → (r σ).val.charpoly = f)
def IsFrobenius (v : Pl K) (σ : GaloisGroup K) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓
def IntegralTraces (m : ℕ) (V : GaloisRep K ℚ_[ℓ] d) : Prop := (∀ᶠ v in cofinite, ∃ f, HasPolynomial V v f) ∧ ∃ b : ℕ, ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ →
  ∃ a : ℤ, (v.asIdeal.absNorm : ℚ_[ℓ]) ^ m * (V σ).val.trace = a ∧ |a| ≤ v.asIdeal.absNorm ^ b
def Arithmetic (r : GaloisRep K (PadicAlgCl ℓ) d) : Prop := (∀ᶠ v in cofinite, ∃ f, HasPolynomial r v f) ∧ ∃ (m e : ℕ) (V : GaloisRep K ℚ_[ℓ] e), IntegralTraces m V ∧
  ∃ (d' : ℕ) (r' : GaloisGroup K →* GL (Fin d') (PadicAlgCl ℓ)), ∀ σ, algebraMap ℚ_[ℓ] _ (V σ).val.trace = (r σ).val.trace + (r' σ).val.trace
def Matches (j : PadicAlgCl ℓ ≃+* ℂ) (r : GaloisRep K (PadicAlgCl ℓ) d) (P : Shifted K) : Prop :=
  ∀ᶠ v in cofinite, HasPolynomial r v ((monic (P.roots v)).map (j.symm : ℂ →+* PadicAlgCl ℓ))

variable (K) in
structure Reciprocity (j : PadicAlgCl ℓ ≃+* ℂ) : Prop where
  toGalois (P : Shifted K) : IsLAlgebraic₂ P → ∃ (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d), Arithmetic r ∧ Semisimple (fun σ => (r σ).val) ∧ Matches j r P
  unique (d : ℕ) (r r' : GaloisRep K (PadicAlgCl ℓ) d) (P : Shifted K) : Semisimple (fun σ => (r σ).val) → Semisimple (fun σ => (r' σ).val) →
    Matches j r P → Matches j r' P → ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹
  irreducible (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d) (P : Shifted K) : IsLAlgebraic₂ P → Matches j r P → (Simple (fun σ => (r σ).val) ↔ P.card = 1)
  toAutomorphic (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d) : Arithmetic r → ∃! P : Shifted K, IsLAlgebraic₂ P ∧ Matches j r P
  integral (m d : ℕ) (V : GaloisRep K ℚ_[ℓ] d) : IntegralTraces m V → ∃ P : Shifted K, IsLAlgebraic₂ P ∧
    ∀ᶠ v in cofinite, ∃ f, HasPolynomial V v f ∧ f.map (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = monic (P.roots v)
  riemann (d : ℕ) (r : GaloisRep K (PadicAlgCl ℓ) d) : Arithmetic r → Simple (fun σ => (r σ).val) → ∃ (π : CuspidalRep K) (w : ℤ),
    IsLAlgebraic₂ {(π, -(w : ℝ) / 2)} ∧ Matches j r {(π, -(w : ℝ) / 2)} ∧ ∃ μ T Λ, IsCompletion {π} μ T Λ ∧ (2 ≤ d → T = 0)
end

structure Algebraicity (π : CuspidalRep K) (x : ℝ) : Prop where
  field : ∃ F : Subfield ℂ, NumberField F ∧ ∀ᶠ v in cofinite, ∀ i, (monic (Shifted.roots {(π, x)} v)).coeff i ∈ F
  pure : ∃ k : ℕ, ∀ᶠ v in cofinite, ∀ z ∈ Shifted.roots {(π, x)} v, IsIntegral ℤ ((q v : ℂ) ^ k * z) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ = q v ^ (-x)
  conjugates (σ : ℂ ≃+* ℂ) : ∃ y : CuspidalRep K × ℝ, IsLAlgebraic₂ {y} ∧ ∀ᶠ v in cofinite, Shifted.roots {y} v = (Shifted.roots {(π, x)} v).map σ

namespace DeRham
open scoped ContDiff
variable {ι : Type} [Fintype ι] {k : ℕ} (Z : Set (ι → ℂ))
abbrev DifferentialForm (ι : Type) [Fintype ι] (k : ℕ) := (ι → ℂ) → (ι → ℂ) [⋀^Fin k]→L[ℝ] ℂ
def IsForm (α : DifferentialForm ι k) : Prop := ContDiffOn ℝ ∞ α {0}ᶜ ∧ ∀ x ≠ 0, ∀ t ≠ (0 : ℂ), ∀ (c : Fin k → ℂ) v, α (t • x) (fun i => t • v i + c i • x) = α x v
def Tangent (x : ι → ℂ) (v : Fin k → ι → ℂ) : Prop := x ∈ Z ∧ ∀ i, ∃ γ : ℝ → ι → ℂ, γ 0 = x ∧ HasDerivAt γ (v i) 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ Z
def VanishesOnTangents (α : DifferentialForm ι k) : Prop := ∀ x v, Tangent Z x v → α x v = 0
def Closed (α : DifferentialForm ι k) : Prop := IsForm α ∧ VanishesOnTangents Z (extDeriv α)
def Exact : ∀ {k : ℕ}, DifferentialForm ι k → Prop
  | 0, α => VanishesOnTangents Z α
  | m + 1, α => ∃ β : DifferentialForm ι m, IsForm β ∧ VanishesOnTangents Z (α - extDeriv β)
def IsClosedOfHodgeType (a b : ℕ) (α : DifferentialForm ι k) : Prop := a + b = k ∧ Closed Z α ∧ ∀ x v (z : ℂ), Tangent Z x v → α x (z • v) = z ^ a * conj z ^ b * α x v
def classes (s : Set (DifferentialForm ι k)) := Submodule.span ℂ ((Submodule.span ℂ {α : DifferentialForm ι k | Exact Z α}).mkQ '' s)
def cohomology (k : ℕ) := classes Z {α : DifferentialForm ι k | Closed Z α}
def piece (k a : ℕ) := classes Z {α : DifferentialForm ι k | IsClosedOfHodgeType Z a (k - a) α}
end DeRham

variable (K) in
structure Variety where
  d : ℕ
  c : ℕ
  S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))
  homogeneous : ∀ f ∈ S, ∃ k, f.IsHomogeneous k
  jacobian : let S' := MvPolynomial.map (algebraMap (𝓞 K) K) '' S
    ∀ x : Fin (d + c + 1) → AlgebraicClosure K, x ≠ 0 → (∀ f ∈ S', MvPolynomial.aeval x f = 0) → ∃ f : Fin c → MvPolynomial (Fin (d + c + 1)) K, (∀ i, f i ∈ S') ∧
      LinearIndependent (AlgebraicClosure K) (fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (f i))) ∧
      ∀ g ∈ S', ∃ u, MvPolynomial.aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range f)

namespace Variety
variable (X : Variety K)
def points {F : Type} [Field F] (φ : 𝓞 K →+* F) : Set (Projectivization F (Fin (X.d + X.c + 1) → F)) := {x | ∀ f ∈ X.S, MvPolynomial.eval₂ φ x.rep f = 0}
def cone (τ : K →+* ℂ) : Set (Fin (X.d + X.c + 1) → ℂ) := {x | x ≠ 0 ∧ ∀ f ∈ X.S, MvPolynomial.eval₂ (τ.comp (algebraMap (𝓞 K) K)) x f = 0}
structure IsAutomorphic (P : ℕ → Isobaric K) : Prop where
  count : ∀ᶠ v : Pl K in cofinite, ∀ (F : Type) [Field F] [Finite F] (φ : 𝓞 K →+* F) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card F = Ideal.absNorm v.asIdeal ^ m →
    ((X.points φ).ncard : ℂ) = ∑ j ∈ Finset.range (2 * X.d + 1), (-1) ^ j * (√(q v) : ℂ) ^ (j * m) * powerSum m ((P j).roots v)
  integral : ∀ j ≤ 2 * X.d, ∀ᶠ v in cofinite, ∃ f : Polynomial ℤ, f.map (Int.castRingHom ℂ) = monic (((P j).roots v).map ((√(q v) : ℂ) ^ j * ·))
  betti : ∀ j ≤ 2 * X.d, ∀ τ, FiniteDimensional ℂ (DeRham.cohomology (X.cone τ) j) ∧ (DeRham.cohomology (X.cone τ) j = ⨆ a, DeRham.piece (X.cone τ) j a) ∧
    (P j).rank = Module.finrank ℂ (DeRham.cohomology (X.cone τ) j)
  hodge : ∀ j ≤ 2 * X.d, ∀ τ, (P j).exponents τ =
    ∑ a ∈ Finset.range (j + 1), Multiset.replicate (Module.finrank ℂ (DeRham.piece (X.cone τ) j a)) ((a : ℂ) - (j : ℂ) / 2)
end Variety

section
variable (p : ℕ) [Fact p.Prime]
abbrev PadicGaloisGroup := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
variable {p} in
@[local simp] theorem norm_gal (σ : PadicGaloisGroup p) (x) : ‖σ x‖ = ‖x‖ := (spectralNorm_eq_of_equiv σ x).symm
theorem norm_pow_sub {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  simpa using mul_le_mul (pow_le_one₀ (n := i) (norm_nonneg _) a) (pow_le_one₀ (n := n - 1 - i) (norm_nonneg _) b) (by positivity) zero_le_one
def Weil : Subgroup (PadicGaloisGroup p × Multiplicative ℤ) where
  carrier := {w | ∃ a b : ℕ, w.2.toAdd = a - b ∧ ∀ x, ‖x‖ ≤ 1 → ‖w.1 x ^ p ^ b - x ^ p ^ a‖ < 1}
  one_mem' := ⟨0, 0, rfl, by simp⟩
  mul_mem' := fun {v w} ⟨a, b, e, h⟩ ⟨c, d, f, j⟩ => ⟨c + a, b + d, by simp [e, f]; ring, fun x l => by
    rw [← sub_add_sub_cancel _ ((w.1 x ^ p ^ a) ^ p ^ d), pow_add, pow_add, pow_mul, pow_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (norm_pow_sub ?_ ?_ _).trans_lt (h (w.1 x) (by simpa)) <;> simpa using pow_le_one₀ (norm_nonneg _) l
    · rw [pow_right_comm]
      refine (norm_pow_sub ?_ ?_ _).trans_lt (j x l) <;> simpa using pow_le_one₀ (norm_nonneg _) l⟩
  inv_mem' := fun {w} ⟨a, b, e, h⟩ => ⟨b, a, by simp [e], fun x l => by simpa [norm_sub_rev] using h (w.1.symm x) (by simpa)⟩
abbrev WeilDeligne : Type := Weil p × Metric.sphere (0 : Quaternion ℝ) 1
def inertia : Subgroup (Weil p) := ((MonoidHom.snd _ _).comp (Weil p).subtype).ker
variable {p}
def lower (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (u : ℝ) : Subgroup (PadicGaloisGroup p) :=
  Subgroup.closure {σ | ∀ x ∈ L, ‖x‖ ≤ 1 → ‖σ x - x‖ ≤ sSup (norm '' {y : PadicAlgCl p | y ∈ L ∧ ‖y‖ < 1}) ^ (u + 1)}
variable (p) in
def upper (s : ℝ) : Subgroup (Weil p) := inertia p ⊓ Subgroup.comap ((MonoidHom.fst _ _).comp (Weil p).subtype)
  (⨅ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] L) (_ : IsGalois ℚ_[p] L) (u ≥ (0 : ℝ))
    (_ : (∫ t in (0 : ℝ)..u, ((lower L t).relIndex (lower L 0) : ℝ)⁻¹) ≤ s - 1), lower L u)
def upperOf (J : Subgroup (Weil p)) (t : ℝ) : Subgroup (Weil p) :=
  J ⊓ ⨅ (s : ℝ) (_ : (∫ r in (0 : ℝ)..s, ((upper p r ⊔ J).relIndex (upper p 0) : ℝ)) ≤ t), upper p s
def mean (J : Subgroup (Weil p)) (F : Weil p → ℂ) : ℂ := letI : MeasurableSpace J := borel J
  ∫ τ : J, F τ ∂Classical.epsilon fun ν : Measure J => ν.IsMulLeftInvariant ∧ IsProbabilityMeasure ν
def swanExponent (J : Subgroup (Weil p)) (F : Weil p → ℂ) : ℝ := ∫ s in Set.Ioi (1 : ℝ), (F 1 - mean (upperOf J s) F).re
def HasDegree (v : Pl K) (g : WeilDeligne p) (j : ℕ) : Prop := (p : ℝ) ^ g.1.val.2.toAdd = q v ^ j
end

def WeilReal : Subgroup (Quaternion ℝ)ˣ where
  carrier := {w | w.val.imJ = 0 ∧ w.val.imK = 0 ∨ w.val.re = 0 ∧ w.val.imI = 0}
  mul_mem' := by rintro a b (⟨h, h'⟩ | ⟨h, h'⟩) (⟨k, k'⟩ | ⟨k, k'⟩) <;> simp [h, h', k, k']
  one_mem' := by simp
  inv_mem' := by rintro a (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [Quaternion.inv_def, h, h']
def logNorm (w : WeilReal) : ℝ := Real.log (‖w.1.val‖ ^ 2)
def phase (w : WeilReal) : ℂ := (w.1.val.re + w.1.val.imI * I) / ‖w.1.val‖
inductive HasShifts : (WeilReal → ℂ) → Multiset ℂ → Prop
  | zero : HasShifts 0 0
  | add {χ μ ψ ν} : HasShifts χ μ → HasShifts ψ ν → HasShifts (χ + ψ) (μ + ν)
  | even (β : ℝ) : HasShifts (fun w => exp (β * logNorm w * I)) {-β * I}
  | odd (β : ℝ) : HasShifts (fun w => exp (β * logNorm w * I) * if phase w = 0 then -1 else 1) {1 - β * I}
  | induced (β : ℝ) {k : ℕ} : 0 < k → HasShifts (fun w => exp (β * logNorm w * I) * (2 * (phase w ^ k).re)) {k / 2 - β * I, k / 2 + 1 - β * I}

section
variable (K) (N : Type) [Field N] [Algebra K N] {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] (d : Fin s → ℕ)
def permute : Gal(N/K) →* MulAut (∀ i, (E i →ₐ[K] N) → ComplexUnitaryGroup₂ (d i)) where
  toFun σ := ⟨⟨fun U i x => U i (σ.symm.toAlgHom.comp x), fun U i x => U i (σ.toAlgHom.comp x),
    fun U => funext₂ fun i x => congrArg (U i) (AlgHom.ext fun a => σ.symm_apply_apply (x a)),
    fun U => funext₂ fun i x => congrArg (U i) (AlgHom.ext fun a => σ.apply_symm_apply (x a))⟩, fun _ _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl
abbrev LGroup : Type := (∀ i, (E i →ₐ[K] N) → ComplexUnitaryGroup₂ (d i)) ⋊[permute K N E d] Gal(N/K)
end

abbrev Qbar : Type := AlgebraicClosure ℚ

structure Langlands : Type 1 where
  Z : Type
  [group : Group Z]
  [topology : TopologicalSpace Z]
  [isGroup : IsTopologicalGroup Z]
  separated : T2Space Z
  split : ∃ C : Subgroup Z, IsCompact (C : Set Z) ∧ Nonempty (Z ≃ₜ* Multiplicative ℝ × C)
  gal : Z →ₜ* (Qbar ≃ₐ[ℚ] Qbar)
  onto : Function.Surjective gal
  padic (p : ℕ) [Fact p.Prime] : Qbar →+* PadicAlgCl p
  fin (p : ℕ) [Fact p.Prime] : WeilDeligne p →ₜ* Z
  gal_fin (p : ℕ) [Fact p.Prime] (g a) : padic p (gal (fin p g) a) = g.1.val.1 (padic p a)
  complex : Qbar →+* ℂ
  inf : WeilReal →ₜ* Z
  gal_inf (w a) : complex (gal (inf w) a) = if phase w = 0 then conj (complex a) else complex a
  χ {F : Type} [Field F] [NumberField F] : (F →+* Qbar) → Isobaric F → Z → ℂ
attribute [instance] Langlands.group Langlands.topology Langlands.isGroup

namespace Langlands
variable (L : Langlands) (ε : K →+* Qbar)
def sub : Subgroup L.Z := (⨅ a, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε a)).comap L.gal.toMonoidHom
def IsParameter (P : Isobaric K) {d : ℕ} (ρ : UnitaryRep (L.sub ε) d) : Prop := ∀ z : L.sub ε, L.χ ε P z = (ρ z).val.trace

structure Bijection : Prop where
  parameter (P : Isobaric K) : ∃ ρ : UnitaryRep (L.sub ε) P.rank, L.IsParameter ε P ρ
  automorphic (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : ∃! P : Isobaric K, L.IsParameter ε P ρ
  cuspidal (P : Isobaric K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : L.IsParameter ε P ρ → (P.card = 1 ↔ Simple fun z => (ρ z).val)
  off (P : Isobaric K) : ∀ z ∉ L.sub ε, L.χ ε P z = 0
  move (P : Isobaric K) (x z : L.Z) : L.χ ((L.gal x : Qbar →+* Qbar).comp ε) P (x * z * x⁻¹) = L.χ ε P z

section
variable (p : ℕ) [Fact p.Prime] (v : Pl K)
def IsPlace : Prop := ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖L.padic p (ε x)‖ < 1
def inertiaOf : Subgroup (Weil p) := inertia p ⊓ (L.sub ε).comap ((L.fin p).toMonoidHom.comp (MonoidHom.inl _ _))
structure AtPrime (P : Isobaric K) : Prop where
  unramified (a) : Satake P v a ↔ ∀ g j, L.fin p g ∈ L.sub ε → HasDegree v g j → L.χ ε P (L.fin p g) = powerSum j a
  factor : ∃ b : Multiset (ℂ × ℕ), (∀ y ∈ b, ‖y.1‖ = 1) ∧ (P.roots v = b.map fun y : ℂ × ℕ => y.1 * ((q v ^ (-(y.2 : ℝ) / 2) : ℝ) : ℂ)) ∧
    ∀ g j, L.fin p g ∈ L.sub ε → HasDegree v g j → 0 < j → mean (L.inertiaOf ε p) (fun τ => L.χ ε P (L.fin p (g * (τ, 1)))) =
      (b.map fun y => y.1 ^ j * (((Polynomial.Chebyshev.U ℝ y.2).eval g.2.val.re : ℝ) : ℂ)).sum
  defined : IsCompact (L.inertiaOf ε p : Set (Weil p)) ∧ (∀ s > 1, IsCompact (upperOf (L.inertiaOf ε p) s : Set (Weil p))) ∧
    IntegrableOn (fun s => (L.χ ε P 1 - mean (upperOf (L.inertiaOf ε p) s) fun τ => L.χ ε P (L.fin p (τ, 1))).re) (Set.Ioi 1)
  conductor : (P.conductor v : ℝ) = P.rank - (P.roots v).card + swanExponent (L.inertiaOf ε p) fun τ => L.χ ε P (L.fin p (τ, 1))
end

structure AtInfinity (P : Isobaric K) : Prop where
  exponents (ε : K →+* Qbar) (w : WeilReal) (ζ : ℂ) : w.1.val = ((exp ζ : ℂ) : Quaternion ℝ) →
    L.χ ε P (L.inf w) = ((P.exponents (L.complex.comp ε)).map fun z => exp (conj z * ζ - z * conj ζ)).sum
  gamma : ∃ μ T Λ, IsCompletion P μ T Λ ∧ HasShifts (fun w => ∑ ε : K →+* Qbar, L.χ ε P (L.inf w)) μ

variable (K) in
structure Transfers : Prop where
  ring (ε : K →+* Qbar) (P Q : Isobaric K) :
    L.χ ε (P + Q) = L.χ ε P + L.χ ε Q ∧ L.χ ε (tensor P Q) = L.χ ε P * L.χ ε Q ∧ L.χ ε (dual P) = star (L.χ ε P)
  lift (ε : K →+* Qbar) (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P) (ρ : ∀ i, UnitaryRep (L.sub ε) (π i).n) :
    IsLift π r P → (∀ i, L.IsParameter ε {π i} (ρ i)) → ∀ z : L.sub ε, L.χ ε P z = (r fun i => ρ i z).val.trace
  restriction (E : Type) [Field E] [NumberField E] [Algebra K E] (ε : E →+* Qbar) (P : Isobaric K) :
    ∀ z ∈ L.sub ε, L.χ ε (baseChange E P) z = L.χ (ε.comp (algebraMap K E)) P z
  induction (E : Type) [Field E] [NumberField E] [Algebra K E] (ε : K →+* Qbar) (P : Isobaric E) :
    L.χ ε (induce K P) = ∑ ε' : E →+* Qbar with ε'.comp (algebraMap K E) = ε, L.χ ε' P
  artin (r : Artin K) (ε : r.N →+* Qbar) (P z σ) : r.Gives P → (∀ a, ε (σ a) = L.gal z (ε a)) → L.χ (ε.comp (algebraMap K r.N)) P z = (r.ρ σ).val.trace
  scalars (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (ε : N →+* Qbar) (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)]
    [∀ i, Algebra K (E i)] (P : ∀ i, Isobaric (E i)) (d : Fin s → ℕ) : (∀ i, (P i).rank = d i) → ∃ l : L.sub (ε.comp (algebraMap K N)) →* LGroup K N E d,
      (∀ z a, ε ((l z).right a) = L.gal z.val (ε a)) ∧
      (∀ z i (x : E i →ₐ[K] N), (l z).right.toAlgHom.comp x = x → ((l z).left i x).val.trace = L.χ (ε.comp x.toRingHom) (P i) z.val) ∧
      ∀ (m : ℕ) (r : LGroup K N E d →* ComplexUnitaryGroup₂ m), (Continuous fun U => r (SemidirectProduct.inl U)) →
        ∃ Q : Isobaric K, ∀ z, (r (l z)).val.trace = L.χ (ε.comp (algebraMap K N)) Q z.val

variable (K) in
structure Laws : Prop where
  bijection (ε : K →+* Qbar) : L.Bijection ε
  finite (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v P) : L.IsPlace ε p v → L.AtPrime ε p v P
  infinite (P : Isobaric K) : L.AtInfinity P
  transfers : L.Transfers K
end Langlands

variable (K) in
structure OverField : Prop where
  foundations : Foundations K
  ramanujan : (∀ π : CuspidalRep K, Ramanujan π) ∧ Main.SelbergConj K
  riemann : Riemann K
  extension : (∀ (E : Type) [Field E] [NumberField E] [Algebra K E], Extension K E) ∧ Mackey K
  strongArtin (r : Artin K) : ∃! P, r.Gives P
  reciprocity (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, Reciprocity K j
  algebraicity (π : CuspidalRep K) (x : ℝ) : IsLAlgebraic₂ {(π, x)} → Algebraicity π x
  functoriality : Lifts K ∧ ∀ π : CuspidalRep K, CuspidalityCriterion π
  satoTate (s : ℕ) (π : Fin s → CuspidalRep K) : ∃ t Γ, SatoTate π t Γ
  artinType (π : CuspidalRep K) : (∀ τ, π.exponents τ = Multiset.replicate π.n 0) → ∃ r : Artin K, r.Gives {π}
  varieties (X : Variety K) : ∃ P, X.IsAutomorphic P

structure Result : Prop where
  group : ∃ L : Langlands, ∀ (F : Type) [Field F] [NumberField F], L.Laws F
  fields (F : Type) [Field F] [NumberField F] : OverField F
  maass : Main.Hecke ∧ Main.Laplace
  quarter : Quarter ∧ LeastEigenvalue

end GeneralLinearForms.MainStatements₂
