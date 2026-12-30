import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.FrobeniusPointCounts

open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open Subgroup (connectedComponentOfOne)
open GeneralLinearForms.SatakeSystemBackground (ten)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Sato2
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

def HasMean (a : Pl K → ℂ) (m : ℂ) : Prop := Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, a v) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 m)
def Density (P : Pl K → Prop) (c : ℂ) : Prop := HasMean (fun v => if P v then 1 else 0) c
abbrev UnitaryGroupProduct₃ (n : J → ℕ) : Type := ∀ i, ComplexUnitaryGroup₂ (n i)
abbrev SpecialUnitaryProduct₂ (n : J → ℕ) : Type := ∀ i, specialUnitaryGroup (Fin (n i)) ℂ

section
variable (a b : Pl K → Multiset ℂ)
def twist (t : ℝ) (v : Pl K) : Multiset ℂ := (a v).map (expImaginaryMul₂ (-t) (Real.log (q v)) * ·)
def FiniteDet : Prop := ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, (a v).prod ^ m = 1
def Moment (k : ℕ) (m : ℂ) : Prop := HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ k) m
def Spread : Prop := (Set.range fun v => ‖(a v).sum‖).Infinite
def Apart : Prop := ∃ᶠ v in cofinite, ‖(a v).sum‖ ≠ ‖(b v).sum‖
def Lacunary : Prop := ¬Density (fun v => (a v).sum = 0) 0
end

section
variable (n : J → ℕ) (α : J → Pl K → Multiset ℂ)
def LawIn (Γ : Subgroup (UnitaryGroupProduct₃ n)) : Prop := CompactSpace Γ ∧ ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = α i v) ∧ Equidistributed g
def Haar : Prop := ∀ [MeasurableSpace (SpecialUnitaryProduct₂ n)] [BorelSpace (SpecialUnitaryProduct₂ n)] (ν : Measure (SpecialUnitaryProduct₂ n)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (Φ : (J → Multiset ℂ) → ℂ),
  (Continuous fun x : ∀ i, Fin (n i) → ℂ => Φ fun i => Finset.univ.val.map (x i)) → ∀ z : J → Pl K → ℂ, (∀ᶠ v in cofinite, ∀ i, z i v ^ n i = (α i v).prod) →
    HasMean (fun v => Φ (α · v) - ∫ s, Φ (fun i => (s i).val.charpoly.roots.map (z i v * ·)) ∂ν) 0
def Law : Prop := ∃ (t : J → ℝ) (Γ : Subgroup (UnitaryGroupProduct₃ n)), (∀ i, FiniteDet (α i) → t i = 0) ∧ LawIn n (fun i => twist (α i) (t i)) Γ ∧
  ((∀ i, Moment (α i) 4 2 ∧ Spread (α i)) → Pairwise (fun i j => Apart (α i) (α j)) →
    (∀ s : UnitaryGroupProduct₃ n, (∀ i, (s i).val.det = 1) → s ∈ Γ) ∧ Haar n fun i => twist (α i) (t i))
end

def Arc (b : J → Pl K → ℝ) (l c : ℝ) : Prop := ∀ x y : J → ℝ, (∀ i, l ≤ x i ∧ x i ≤ y i ∧ y i ≤ 2) →
  Density (fun v => ∀ i, b i v ∈ Set.Icc (x i) (y i)) ((∏ i, c * ∫ t in x i..y i, √(4 - t ^ 2) / (2 * Real.pi) : ℝ) : ℂ)
def Circles (b : J → Pl K → ℂ) (P : Prop) : Prop := Arc (fun i v => ‖b i v‖) 0 2 ∧
  (P → (∀ᶠ v in cofinite, ∀ i, (b i v).im = 0) ∧ Arc (fun i v => (b i v).re) (-2) 1)

def IsClassFun {Γ : Type} [Group Γ] (F : Γ → ℂ) : Prop := ∀ x y, F (x * y * x⁻¹) = F y
def IsArtin {M : Type} [Field M] [Algebra K M] (v : Pl K) (σ : Gal(M/K)) : Prop :=
  ∃ w : Ideal (𝓞 M), w.IsPrime ∧ w.LiesOver v.asIdeal ∧ ∀ x : 𝓞 M, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ w
def Splits (M : Type) [Field M] [Algebra K M] (v : Pl K) : Prop := IsArtin v (1 : Gal(M/K))
def ev (P : MvPolynomial (J × ℤ) ℂ) (a : J → Multiset ℂ) : ℂ := MvPolynomial.eval (fun p => ((a p.1).map (· ^ p.2)).sum) P
def cutOut {X : Type} [Fintype X] (R : Set (X → ℤ)) : Set (X → Circle) := {c | ∀ k ∈ R, ∏ b, c b ^ k b = 1}
def restrict (E : Type) [Field E] [NumberField E] [Algebra K E] (a : Pl K → Multiset ℂ) (w : Pl E) : Multiset ℂ :=
  (a (w.under (𝓞 K))).map (· ^ w.asIdeal.inertiaDeg (𝓞 K))

structure Components (n : J → ℕ) (α : J → Pl K → Multiset ℂ) : Type 1 where
  Γ : Subgroup (UnitaryGroupProduct₃ n)
  [compact : CompactSpace Γ]
  g : Pl K → Γ
  roots : ∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = α i v
  law : Equidistributed g
  M : Type
  [field : Field M]
  [numberField : NumberField M]
  [algebra : Algebra K M]
  [galois : IsGalois K M]
  κ : Γ →ₜ* Gal(M/K)
  onto : Function.Surjective κ
  ker : ∀ x, κ x = 1 ↔ x ∈ connectedComponentOfOne Γ
  artin : ∀ᶠ v in cofinite, IsArtin v (κ (g v))
attribute [instance] Components.compact Components.field Components.numberField Components.algebra Components.galois

namespace Components
structure Laws {n : J → ℕ} {α : J → Pl K → Multiset ℂ} (D : Components n α) : Prop where
  independent [MeasurableSpace D.Γ] [BorelSpace D.Γ] (μ : Measure D.Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
    (σ : Pl K → Gal(N/K)) (h : Gal(N/K) → ℂ) (F : D.Γ → ℂ) : (∀ᶠ v in cofinite, IsArtin v (σ v)) → IsClassFun h → IsClassFun F → Continuous F →
      HasMean (fun v => (F (D.g v) - ⨍ y in connectedComponent (D.g v), F y ∂μ) * h (σ v)) 0
  largest (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] : (∀ᶠ v : Pl K in cofinite, Splits D.M v → Splits N v) ↔
    ∃ ε > (0 : ℝ), ∀ᶠ v in cofinite, (∀ i, ∀ z ∈ α i v, ‖z - 1‖ < ε) → Splits N v
  density (P : MvPolynomial (J × ℤ) ℂ) : Density (fun v => ev P (α · v) = 0) (Nat.card {s // ∀ x, D.κ x = s → ev P (fun i => unitaryMatrixEigenvalues (x.val i)) = 0} / Module.finrank K D.M)

variable (𝒢 : FieldClass) {P : J → Isobaric K} (D : Components (fun i => (P i).rank) fun i => (P i).roots)
def IsCM : Prop := ∀ x y : connectedComponentOfOne D.Γ, Commute x y
variable (P) in
def Abelian (E : Type) [Field E] [NumberField E] [Algebra K E] (χ : (Σ i, Fin (P i).rank) → CuspidalRep E) : Prop :=
  (∀ b, (χ b).n = 1) ∧ ∀ᶠ w in cofinite, ∀ i, restrict E (P i).roots w = ∑ a, (χ ⟨i, a⟩).roots w

structure Exact : Prop where
  unramified (v : Pl K) : (∀ i, (P i).conductor v = 0) →
    (∀ (Q : Pl D.M) (σ : Gal(D.M/K)), Q.under (𝓞 K) = v → (∀ x : 𝓞 D.M, σ • x - x ∈ Q.asIdeal) → σ = 1) ∧ ∃ x ∈ D.Γ, ∀ i, unitaryMatrixEigenvalues (x i) = (P i).roots v
  baseChange (E : Type) [Field E] [NumberField E] [Algebra K E] : 𝒢 E → ∃ (j : D.M →+* Qbar) (e : E →+* Qbar) (H : Subgroup D.Γ),
    j.comp (algebraMap K _) = e.comp (algebraMap K _) ∧ (∀ x, x ∈ H ↔ ∀ m, j m ∈ Set.range e → D.κ x m = m) ∧
    LawIn _ (fun i => restrict E (P i).roots) (H.map D.Γ.subtype)
  infinite : ∃ h : (K →+* ℂ) → Multiplicative ℂ →ₜ* D.Γ,
    (∀ τ ζ i, unitaryMatrixEigenvalues ((h τ (.ofAdd ζ)).val i) = ((P i).exponents τ).map fun z => exp (conj z * ζ - z * conj ζ)) ∧
    (Subgroup.normalClosure (⋃ τ, Set.range (h τ))).topologicalClosure = connectedComponentOfOne D.Γ
  cm (E : Type) [Field E] [NumberField E] [Algebra K E] (χ) : 𝒢 E → Abelian P E χ → D.IsCM
  torus : 𝒢 D.M → D.IsCM → ∃ (χ : _) (z : _ → (D.M →+* ℂ) → ℂ) (c : connectedComponentOfOne D.Γ →ₜ* ((Σ i, Fin (P i).rank) → Circle)), Abelian P D.M χ ∧
    (∀ b τ, (χ b).exponents τ = {z b τ}) ∧ Function.Injective c ∧ (∀ y i, unitaryMatrixEigenvalues (y.val.val i) = Finset.univ.val.map fun a => (c y ⟨i, a⟩ : ℂ)) ∧
    Set.range c = cutOut {k | ∀ τ, ∑ b, k b * z b τ = 0}
end Components

section
variable {d : ℕ} (a : Pl K → Multiset ℂ) (H : Subgroup (ComplexUnitaryGroup₂ d))
def Ratios (b : Multiset ℂ) : Prop := ∀ i j k l : b, i ≠ j → (i : ℂ) * l = k * j → i = k ∧ j = l
def Gaps (b : Multiset ℂ) : Prop := ∀ i j k l : b, i ≠ j → (i : ℂ) + l = k + j → i = k ∧ j = l
def DistinctProductsExcept (c : ℂ) (b : Multiset ℂ) : Prop := b.Nodup ∧ ∀ i j k l : b, i ≠ j → (i : ℂ) * l = k * j → (i = k ∧ j = l) ∨ (i : ℂ) * l = c
def DistinctSumsExceptZero (b : Multiset ℂ) : Prop := b.Nodup ∧ ∀ i j k l : b, i ≠ j → (i : ℂ) + l = k + j → (i = k ∧ j = l) ∨ (i : ℂ) + l = 0
def Full : Prop := ∀ s : ComplexUnitaryGroup₂ d, s.val.det = 1 → s ∈ H
def Monomial : Prop := ∃ V : ComplexUnitaryGroup₂ d, (∀ s ∈ H, ∃ σ : Equiv.Perm (Fin d), ∀ i j, i ≠ σ j → (V⁻¹ * s * V).val i j = 0) ∧
  ∀ s : ComplexUnitaryGroup₂ d, s.val.IsDiag → s.val.det = 1 → V * s * V⁻¹ ∈ H
def Holds (B : ComplexUnitaryGroup₂ d) (ε : ℂ) : Prop := ∀ s : ComplexUnitaryGroup₂ d, s.valᵀ * B.val * s.val = B.val → (ε = 1 → s.val.det = 1) → s ∈ H
def avg (e : ℕ) (h : ℝ → ℂ) : ℂ :=
  if e = 0 then ∫ t in (0 : ℝ)..1, h ‖1 + exp (2 * Real.pi * t * I)‖ else (∑ j ∈ Finset.range e, h ‖1 + exp (2 * Real.pi * j / e * I)‖) / e
def Triangle (p r : ℕ) : Prop := ∀ h : ℝ → ℂ, Continuous h → HasMean (fun v => h ‖(a v).sum‖) ((avg 2 h + avg p h + avg r h - h 2) / 2)
def Klein (Q : Type) [Group Q] (p r : ℕ) : Prop := (p = 2 ∧ 2 ≤ r ∧ Nonempty (Q ≃* DihedralGroup r)) ∨ p = 3 ∧
  ((r = 3 ∧ Nonempty (Q ≃* alternatingGroup (Fin 4))) ∨ (r = 4 ∧ Nonempty (Q ≃* Equiv.Perm (Fin 4))) ∨ r = 5 ∧ Nonempty (Q ≃* alternatingGroup (Fin 5)))

structure SatoTateGroupClassification : Prop where
  irreducible : Simple fun s : H => s.val.val
  finite : ¬Spread a ↔ Finite (H ⧸ Subgroup.center H)
  full : Full H ↔ ¬Lacunary a ∧ ∃ᶠ v in cofinite, Ratios (a v)
  one : ¬Lacunary a → (∃ s ∈ H, Ratios (unitaryMatrixEigenvalues s)) → Full H
  prime : d.Prime → Lacunary a → Spread a → Monomial H
  two : d = 2 → (¬Lacunary a → Full H) ∧ (Lacunary a → Spread a → Triangle a 2 0) ∧ (¬Spread a → ∃ p r, Klein (H ⧸ Subgroup.center H) p r ∧ Triangle a p r)
  three : d = 3 → ¬Lacunary a → Full H ∨ ∃ B : ComplexUnitaryGroup₂ d, B.valᵀ = B.val ∧ Holds H B 1 ∧ ∀ s ∈ H, ∃ c : ℂ, s.valᵀ * B.val * s.val = c • B.val
end

structure Projection {n : J → ℕ} (α : J → Pl K → Multiset ℂ) (Γ : Subgroup (UnitaryGroupProduct₃ n)) (i : J) : Prop where
  named : SatoTateGroupClassification (α i) (Γ.map (Pi.evalMonoidHom _ i))
  form (k : J → ℤ) : (∀ᶠ v in cofinite, (α i v).sum = conj (α i v).sum * ∏ j, (α j v).prod ^ k j) →
    ∃ (B : ComplexUnitaryGroup₂ (n i)) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ B.valᵀ = ε • B.val ∧ (∀ x ∈ Γ, (x i).valᵀ * B.val * (x i).val = (∏ j, (x j).val.det ^ k j) • B.val) ∧
      HasMean (fun v => powerSum 2 (α i v) / ∏ j, (α j v).prod ^ k j) ε ∧
      (3 ≤ n i → Spread (α i) → Moment (α i) 4 3 → Holds (Γ.map (Pi.evalMonoidHom _ i)) B ε)
  similitudes (B : ComplexUnitaryGroup₂ (n i)) (ε : ℂ) : ¬Lacunary (α i) → ε = 1 ∨ ε = -1 → B.valᵀ = ε • B.val → (∀ x ∈ Γ, ∃ c : ℂ, (x i).valᵀ * B.val * (x i).val = c • B.val) →
    (∃ x ∈ Γ, ∃ c : ℂ, (x i).valᵀ * B.val * (x i).val = c • B.val ∧ DistinctProductsExcept c (unitaryMatrixEigenvalues (x i))) → Holds (Γ.map (Pi.evalMonoidHom _ i)) B ε

def IsTwist (π π' η : CuspidalRep K) : Prop := η.n = 1 ∧ ∀ᶠ v in cofinite, π.roots v = ten (η.roots v) (π'.roots v)
def Dihedral (π : CuspidalRep K) : Prop := ∃ η : CuspidalRep K, (∃ᶠ v in cofinite, η.roots v ≠ {1}) ∧ IsTwist π π η

def infiniteAdele (x : mixedEmbedding.mixedSpace K) : Ad K := ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x, 0)
def near (φ : G K 2 → ℂ) (g : G K 2) (A : Fin 2 → Fin 2 → mixedEmbedding.mixedSpace K) : ℂ :=
  if h : IsUnit (1 + (of A).map infiniteAdele) then φ (g * h.unit) else 0
def atEmbedding (τ : K →+* ℂ) (z : ℂ) : mixedEmbedding.mixedSpace K := (fun w => if w.val.embedding = τ then z.re else 0,
  fun w => if w.val.embedding = τ then z else if w.val.embedding = ComplexEmbedding.conjugate τ then conj z else 0)
def along (τ : K →+* ℂ) (i j : Fin 2) (φ : G K 2 → ℂ) (g : G K 2) : ℂ :=
  (deriv (fun t : ℝ => near φ g (t • single i j (atEmbedding τ 1))) 0 - I * deriv (fun t : ℝ => near φ g (t • single i j (atEmbedding τ I))) 0) / (InfinitePlace.mk τ).mult
structure HasExponents (φ : G K 2 → ℂ) (τ : K →+* ℂ) (s t : ℂ) : Prop where
  smooth (g) : ContDiffAt ℝ 2 (near φ g) 0
  centre (g) : ∑ i, along τ i i φ g = (s + t) * φ g
  casimir (g) : ∑ i, ∑ j, along τ i j (along τ j i φ) g = (s ^ 2 + t ^ 2 - 1 / 2) * φ g

variable (K) in
structure RankTwo : Prop where
  satake (π : CuspidalRep K) : ∃ φ ∈ π.forms, ∀ᶠ v in cofinite, Sat v φ (π.roots v)
  law (J : Type) [Fintype J] (π : J → CuspidalRep K) : (∀ i, (π i).n = 2) → Law (fun _ => 2) fun i => (π i).roots
  square (π : CuspidalRep K) (t : ℝ) : π.n = 2 → Moment (twist π.roots t) 2 1
  fourth (π : CuspidalRep K) : π.n = 2 → ¬Dihedral π → Moment π.roots 4 2
  spread (φ : G K 2 → ℂ) (a : Pl K → Multiset ℂ) (s t : (K →+* ℂ) → ℂ) : IsCuspForm φ → FiniteLevel φ → (∀ᶠ v in cofinite, Sat v φ (a v)) →
    (∀ τ, HasExponents φ τ (s τ) (t τ)) → (Spread a ↔ s ≠ t)
  apart (π π' : CuspidalRep K) : π.n = 2 → π'.n = 2 → ¬Dihedral π → (¬∃ η, IsTwist π π' η) → Apart π.roots π'.roots
  circles (J : Type) [Fintype J] (π : J → CuspidalRep K) : (∀ i, (π i).n = 2 ∧ ¬Dihedral (π i) ∧ Spread (π i).roots) → Pairwise (fun i j => ¬∃ η, IsTwist (π i) (π j) η) →
    Circles (fun i v => ((π i).roots v).sum) (∀ᶠ v in cofinite, ∀ i, ((π i).roots v).prod = 1)
  components (J : Type) [Fintype J] (π : J → CuspidalRep K) : (∀ i, (π i).n = 2) → ∃ t : J → ℝ, (∀ i, FiniteDet (π i).roots → t i = 0) ∧
    ∃ D : Components (fun _ => 2) fun i => twist (π i).roots (t i), D.Laws

section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ContDiff Laplacian
variable {N : ℕ} (χ : DirichletCharacter ℂ N)
structure IsMaassEigenform (μ : ℂ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ n : ℕ, (fun z : ℍ => f (γ • z)) =O[atImInfty] fun z => z.im ^ n
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0
  ne_zero : f ≠ 0
  hecke (p : ℕ) : p.Prime → ¬p ∣ N → ∀ z : ℍ, (χ p * f (ofComplex (p * z)) + ∑ b ∈ Finset.range p, f (ofComplex ((z + b) / p))) / √(p : ℝ) = a p * f z
structure IsHolomorphicEigenform {k : ℤ} (f : CuspForm (Gamma1 N) k) (a : ℕ → ℂ) : Prop where
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * (γ 1 0 * z + γ 1 1 : ℂ) ^ k * f z
  ne_zero : f ≠ 0
  hecke (p : ℕ) : p.Prime → ¬p ∣ N → ∀ z : ℍ, χ p * (p : ℂ) ^ (k - 1) * f (ofComplex (p * z)) + (∑ b ∈ Finset.range p, f (ofComplex ((z + b) / p))) / p = a p * f z
def IsDihedral (a : ℕ → ℂ) : Prop := ∃ m > 0, ∃ η : DirichletCharacter ℂ m, η ≠ 1 ∧ ∀ᶠ p : ℕ in atTop, p.Prime → η p * a p = a p

structure HalfPlane : Prop where
  maass : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) μ f a, IsMaassEigenform χ μ f a → (N = 1 ∨ μ ≠ 1 / 4 ∧ ¬IsDihedral a) →
    Circles (fun (_ : Unit) (v : Pl ℚ) => a v.asIdeal.absNorm) (χ = 1)
  holomorphic : ∀ N > 0, ∀ (χ : DirichletCharacter ℂ N) (w : ℕ) (f : CuspForm (Gamma1 N) (w + 1)) a, IsHolomorphicEigenform χ f a →
    (N = 1 ∨ w ≠ 0 ∧ ¬IsDihedral a) → Circles (fun (_ : Unit) (v : Pl ℚ) => a v.asIdeal.absNorm / (√(v.asIdeal.absNorm : ℝ) : ℂ) ^ w) (χ = 1)
end

def Normalised (π : CuspidalRep K) : Prop := ∀ φ ∈ π.vectors, ∀ (z : (Ad K)ˣ) (t : ℝ), 0 < t →
  InfiniteAdeleRing.ringEquiv_mixedSpace K z.val.1 = algebraMap ℝ _ t → z.val.2 = 1 → ∀ g, φ (blockScalarDiagonal π.n z * g) = φ g
def Normal (P : Isobaric K) : Prop := (∃ π : CuspidalRep K, P = {π} ∧ (Normalised π ∨ FiniteDet π.roots)) ∨ ∀ᶠ v in cofinite, ∀ z ∈ P.roots v, IsAlgebraic ℚ z
def tensorPower {n : ℕ} (j : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin j → Fin n) (Fin j → Fin n) ℂ := of fun a b => ∏ i, A (a i) (b i)
structure Moments (π : CuspidalRep K) (H : Subgroup (ComplexUnitaryGroup₂ π.n)) : Prop where
  compact : CompactSpace H
  law [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (Φ : Multiset ℂ → ℂ) :
    (Continuous fun x : Fin π.n → ℂ => Φ (Finset.univ.val.map x)) → HasMean (fun v => Φ (π.roots v)) (∫ s, Φ (unitaryMatrixEigenvalues s.val) ∂μ)
  moments (j l : ℕ) : PrimeSum (fun v => (π.roots v).sum ^ j * conj (π.roots v).sum ^ l) fun x =>
    (Set.finrank ℂ {T : Matrix (Fin l → Fin π.n) (Fin j → Fin π.n) ℂ | ∀ s ∈ H, T * tensorPower j s.val = tensorPower l s.val * T} : ℕ) * x

structure Free : Prop where
  halfPlane : HalfPlane
  rankTwo (K : Type) [Field K] [NumberField K] : RankTwo K
  varieties (K : Type) [Field K] [NumberField K] (J : Type) [Fintype J] (α : J → Pl K → Multiset ℂ) : (∀ i, Variety.OfVariety (α i)) →
    ∃ (n : J → ℕ) (D : Components n α), D.Laws
  groups (K : Type) [Field K] [NumberField K] (J : Type) [Fintype J] (n : J → ℕ) (α : J → Pl K → Multiset ℂ) (Γ : Subgroup (UnitaryGroupProduct₃ n)) (i : J) :
    LawIn n α Γ → Moment (α i) 2 1 → Projection α Γ i
  connected (𝒢 : FieldClass) (J : Type) [Fintype J] (P : J → Isobaric ℚ) (D : Components (fun i => (P i).rank) fun i => (P i).roots) :
    D.Exact 𝒢 → (∀ v i, (P i).conductor v = 0) → ConnectedSpace D.Γ
  levelOne (π : CuspidalRep ℚ) : Normal {π} → (∀ v, π.conductor v = 0) → ¬Lacunary π.roots

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  law (J : Type) [Fintype J] (π : J → CuspidalRep K) : Law (fun i => (π i).n) fun i => (π i).roots
  moments (π : CuspidalRep K) : Normalised π → ∃ H, Moments π H
  square (π : CuspidalRep K) (t : ℝ) : Moment (twist π.roots t) 2 1
  fourth (π α : CuspidalRep K) : (∀ᶠ v in cofinite, (α.roots v).sum = (‖(π.roots v).sum‖ : ℂ) ^ 2 - 1) → Moment π.roots 4 2
  spread (π : CuspidalRep K) : Spread π.roots ↔ π.HasDistinctExponents
  components (J : Type) [Fintype J] (P : J → Isobaric K) : (∀ i, Normal (P i)) →
    ∃ D : Components (fun i => (P i).rank) fun i => (P i).roots, D.Laws ∧ D.Exact 𝒢
  cuspidal (π : CuspidalRep K) (E : Type) [Field E] [NumberField E] [Algebra K E] : 𝒢 E → ¬Lacunary π.roots → (baseChange E {π}).card = 1
  criteria (π : CuspidalRep K) : Normal {π} → ¬Lacunary π.roots → ((∃ v, π.conductor v = 0 ∧ Ratios (π.roots v)) ∨ (∃ τ, Gaps (π.exponents τ)) ∨
    π.n = 3 ∧ ∃ᶠ v in cofinite, ∀ c : ℂ, π.roots v ≠ (π.roots v).map (conj · * c)) → Haar (fun _ : Unit => π.n) fun _ => π.roots
  selfDual (π : CuspidalRep K) : (∀ᶠ v in cofinite, π.roots v = (π.roots v).map conj) → ¬Lacunary π.roots →
    ((∃ v, π.conductor v = 0 ∧ DistinctProductsExcept 1 (π.roots v)) ∨ ∃ τ, DistinctSumsExceptZero (π.exponents τ)) →
    ∃ (Γ : Subgroup (UnitaryGroupProduct₃ fun _ : Unit => π.n)) (B : ComplexUnitaryGroup₂ π.n) (ε : ℂ), LawIn _ (fun _ => π.roots) Γ ∧ (ε = 1 ∨ ε = -1) ∧ B.valᵀ = ε • B.val ∧
      HasMean (fun v => powerSum 2 (π.roots v)) ε ∧ (∀ x ∈ Γ, (x ()).valᵀ * B.val * (x ()).val = B.val) ∧ Holds (Γ.map (Pi.evalMonoidHom _ ())) B ε

variable (K) in
structure OnTransfers : Prop where
  lacunary (π : CuspidalRep K) : ¬Lacunary π.roots ↔ ∀ (E : Type) [Field E] [NumberField E] [Algebra K E], (baseChange E {π}).card = 1

end GeneralLinearForms.MainStatements₂.Sato2
