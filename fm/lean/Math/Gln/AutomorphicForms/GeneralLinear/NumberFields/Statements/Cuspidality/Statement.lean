import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter Topology Complex RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground (ten)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Cusps2
variable {K : Type} [Field K] [NumberField K]

def DualBy (π η : CuspidalRep K) : Prop := η.n = 1 ∧ tensor (dual {π}) {η} = {π}
def DetIs (π η : CuspidalRep K) (k : ℕ) : Prop := ∀ᶠ v in cofinite, (π.roots v).prod = (η.roots v).prod ^ k

structure Powers (π : CuspidalRep K) : Prop where
  altDual (j k : ℕ) : j + k = π.n → ((altPow j π).card = 1 ↔ (altPow k π).card = 1)
  twist : SelfTwist {π} → (symPow 2 π).card ≠ 1 ∧ (4 ≤ π.n → (altPow 2 π).card ≠ 1)
  exterior : π.HasDistinctExponents → π.AdjointCuspidal → ∀ k ≤ π.n, (altPow k π).card = 1
  selfDual (η : CuspidalRep K) (k : ℕ) : π.HasDistinctExponents → DualBy π η → 2 ≤ k → k + 2 ≤ π.n →
    ((altPow k π).card = 1 ↔ (altPow 2 π).card = 1 ∧ ¬ (2 * k = π.n ∧ DetIs π η k))
  four : π.n = 4 → ((altPow 2 π).card = 1 ↔ ¬ SelfTwist {π} ∧ ¬ ∃ η, DualBy π η ∧ DetIs π η 2)

def torus (l : Multiset ℂ) (ζ : ℂ) : Multiset ℂ := l.map fun z => exp (conj z * ζ - z * conj ζ)
def sums (l l' : Multiset ℂ) : Multiset ℂ := l.bind fun z => l'.map (z + ·)

variable (K) in
structure Infinity : Prop where
  card (P : Isobaric K) (τ) : (P.exponents τ).card = P.rank
  of_one : (one K).rank = 1 ∧ ∀ τ, (one K).exponents τ = {0}
  of_dual (P : Isobaric K) : (dual P).rank = P.rank ∧ (dual P).card = P.card ∧ ∀ τ, (dual P).exponents τ = (P.exponents τ).map (-·)
  of_tensor (P Q : Isobaric K) : (tensor P Q).rank = P.rank * Q.rank ∧ ∀ τ, (tensor P Q).exponents τ = sums (P.exponents τ) (Q.exponents τ)
  of_lift (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P : Isobaric K) : IsLift π r P → P.rank = m ∧
    ∀ τ ζ (U : Compact π), (∀ i, unitaryMatrixEigenvalues (U i) = torus ((π i).exponents τ) ζ) → unitaryMatrixEigenvalues (r U) = torus (P.exponents τ) ζ
  of_symPow (π : CuspidalRep K) (k : ℕ) : (symPow k π).rank = (π.n + k - 1).choose k ∧ ∀ τ ζ, torus ((symPow k π).exponents τ) ζ = symmetric k (torus (π.exponents τ) ζ)
  of_altPow (π : CuspidalRep K) (k : ℕ) : (altPow k π).rank = π.n.choose k ∧ ∀ τ, (altPow k π).exponents τ = ((π.exponents τ).powersetCard k).map Multiset.sum

section
variable (K) (E : Type) [Field E] [NumberField E] [Algebra K E]

structure InfinityAlong : Prop where
  of_baseChange (P : Isobaric K) : (baseChange E P).rank = P.rank ∧ ∀ τ, (baseChange E P).exponents τ = P.exponents (τ.comp (algebraMap K E))
  of_induce (P : Isobaric E) : (induce K P).rank = P.rank * Module.finrank K E ∧
    ∀ τ, (induce K P).exponents τ = ∑ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, P.exponents τ'
  of_tensorInduction (P : Isobaric E) (Q : Isobaric K) : (∀ᶠ v in cofinite, ∀ j : ℕ, powerSum j (Q.roots v) = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v},
      powerSum (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (P.roots w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) →
    ∀ τ ζ, (torus (Q.exponents τ) ζ).sum = ∏ τ' : E →+* ℂ with τ'.comp (algebraMap K E) = τ, (torus (P.exponents τ') ζ).sum
  of_asai (c : Gal(E/K)) (P : Isobaric E) (s : ℂ) (Q : Isobaric K) : Module.finrank K E = 2 → c ≠ 1 → s = 1 ∨ s = -1 → (∀ᶠ w : Pl E in cofinite,
      (∀ w' : Pl E, w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → Q.roots (w.under (𝓞 K)) = ten (P.roots w) (P.roots w')) ∧
      (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Q.roots (w.under (𝓞 K)) = (P.roots w).map (s * ·) + (exterior 2 (P.roots w)).bind (Polynomial.nthRoots 2))) →
    ∀ τ : E →+* ℂ, Q.exponents (τ.comp (algebraMap K E)) = sums (P.exponents τ) (P.exponents (τ.comp (c : E →+* E)))

variable {K} in
def OnNorms (η : CuspidalRep K) : Prop := η.n = 1 ∧ baseChange E {η} = one E
variable {K E} in
def conjugate (σ : Gal(E/K)) (P : Isobaric E) : Isobaric E := along (σ : E →+* E) P

structure AnyExtension : Prop where
  add : (∀ P Q : Isobaric K, baseChange E (P + Q) = baseChange E P + baseChange E Q) ∧ ∀ P Q : Isobaric E, induce K (P + Q) = induce K P + induce K Q
  source : (∀ P : Isobaric K, (baseChange E P).card = 1 → P.card = 1) ∧ ∀ P : Isobaric E, (induce K P).card = 1 → P.card = 1
  frobenius (π : CuspidalRep K) (δ : CuspidalRep E) : (induce K ({δ} : Isobaric E)).count π = (baseChange E ({π} : Isobaric K)).count δ

structure GaloisExtension : Prop where
  formula (P : Isobaric E) : baseChange E (induce K P) = ∑ σ : Gal(E/K), conjugate σ P
  induced (δ : CuspidalRep E) : (induce K ({δ} : Isobaric E)).card = 1 ↔ ∀ σ : Gal(E/K), conjugate σ {δ} = {δ} → σ = 1

structure AbelianExtension : Prop where
  characters (α : CuspidalRep K) : α ∈ induce K (one E) ↔ OnNorms E α
  cuspidal (π : CuspidalRep K) : (baseChange E {π}).card = 1 ↔ ¬ ∃ η, OnNorms E η ∧ {η} ≠ one K ∧ tensor {π} {η} = {π}
  fibres (π π' : CuspidalRep K) : baseChange E {π} = baseChange E {π'} ↔ ∃ η, OnNorms E η ∧ tensor {π} {η} = {π'}

structure CyclicExtension : Prop where
  induced (π : CuspidalRep K) : (baseChange E {π}).card ≠ 1 ↔ ∃ δ : CuspidalRep E, induce K ({δ} : Isobaric E) = {π}
  descent (δ : CuspidalRep E) : (∀ σ : Gal(E/K), conjugate σ {δ} = {δ}) ↔ ∃ π : CuspidalRep K, baseChange E {π} = {δ}

variable (N : Type) [Field N] [NumberField N] [Algebra K N]
def IsClosure : Prop := Nonempty (E →ₐ[K] N) ∧ ∀ σ : Gal(N/K), (∀ x : E →ₐ[K] N, σ.toAlgHom.comp x = x) → σ = 1
def Doubly : Prop := ∀ x y x' y' : E →ₐ[K] N, x ≠ y → x' ≠ y' → ∃ σ : Gal(N/K), σ.toAlgHom.comp x = x' ∧ σ.toAlgHom.comp y = y'

variable (𝒢 : FieldClass)
structure PrimeExtension : Prop where
  doubly : Doubly K E N → ∃ α : CuspidalRep K, induce K (one E) = one K + {α} ∧
    ∀ π : CuspidalRep K, ((baseChange E {π}).card = 1 ↔ α ∉ tensorDual₂ π) ∧ (π.n ^ 2 < Module.finrank K E → (baseChange E {π}).card = 1)
  soluble (M : IntermediateField K N) : IsGalois K M → Module.finrank M N = Module.finrank K E → 𝒢 M → 𝒢 N → ∀ π : CuspidalRep K, (baseChange E {π}).card = 1 ↔
    ∀ δ δ' η : CuspidalRep M, OnNorms N η → tensor {δ} {η} = {δ'} → δ ∈ baseChange M ({π} : Isobaric K) → δ' ∈ baseChange M ({π} : Isobaric K) → {η} = one M

structure InGalois : Prop where
  formula : 𝒢 N → ∀ P : Isobaric E, baseChange N (induce K P) = ∑ x : E →ₐ[K] N, along x.toRingHom P
  criterion : (∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x.fieldRange ⊔ y.fieldRange = ⊤ → 𝒢 F) → ∀ δ : CuspidalRep E, (induce K ({δ} : Isobaric E)).card = 1 ↔
    ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ → ∀ α ∈ along x.toRingHom {δ}, α ∉ along y.toRingHom {δ}
  prime : (Module.finrank K E).Prime → IsClosure K E N → PrimeExtension K E N 𝒢
end

structure Free : Prop where
  torus (l l' : Multiset ℂ) : (∀ ζ, (torus l ζ).sum = (torus l' ζ).sum) → l = l'
  burnside (K E N : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N] [IsGalois K N] :
    (Module.finrank K E).Prime → IsClosure K E N → Doubly K E N ∨ ∃ M : IntermediateField K N, IsGalois K M ∧ Module.finrank M N = Module.finrank K E

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  meanSquare (P : Isobaric K) : P.card = 1 ↔
    Tendsto (DirichletMeans.mean ∅ fun v => (P.roots v).sum * conj (P.roots v).sum) (𝓝[>] 1) (𝓝 1)
  powers (π : CuspidalRep K) : Powers π
  infinity : Infinity K
  extension (E : Type) [Field E] [NumberField E] [Algebra K E] : 𝒢 E → InfinityAlong K E ∧ AnyExtension K E
  galois (E : Type) [Field E] [NumberField E] [Algebra K E] [IsGalois K E] : 𝒢 E → GaloisExtension K E ∧
    ((∀ σ τ : Gal(E/K), σ * τ = τ * σ) → AbelianExtension K E) ∧ ((Module.finrank K E).Prime → CyclicExtension K E)
  inGalois (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N] [IsGalois K N] :
    𝒢 E → Nonempty (E →ₐ[K] N) → InGalois K E N 𝒢

end GeneralLinearForms.MainStatements₂.Cusps2
