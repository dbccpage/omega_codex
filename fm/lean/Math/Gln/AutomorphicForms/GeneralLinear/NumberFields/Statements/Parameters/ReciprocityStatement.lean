import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.FieldClass

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Kronecker Classical

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Recip

def Subquotient {Γ k : Type} [Group Γ] [Field k] {d n : ℕ} (r : Γ → GL (Fin d) k) (s : Γ → GL (Fin n) k) : Prop :=
  ∃ (m : ℕ) (t : Γ →* GL (Fin m) k) (B : Matrix (Fin n) (Fin m) k) (A : Matrix (Fin d) (Fin m) k), Function.Injective B.mulVec ∧ Function.Surjective A.mulVec ∧
    ∀ g, (s g).val * B = B * (t g).val ∧ A * (t g).val = (r g).val * A
def Isomorphic {Γ k : Type} [Field k] {d : ℕ} (r r' : Γ → GL (Fin d) k) : Prop := ∃ A : GL (Fin d) k, ∀ g, r' g = A * r g * A⁻¹
def OfWeight (a : ℕ) (l : Multiset ℂ) : Prop := ∀ z ∈ l, ∃ h : ℕ, h ≤ a ∧ z = (h : ℂ) - (a : ℂ) / 2

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}

def polynomial (α : Pl K → Multiset ℂ) (a : ℕ) (v : Pl K) : Polynomial ℂ := ((α v).map fun z => Polynomial.X - Polynomial.C ((√(q v) : ℂ) ^ a * z)).prod
def IsWeil (α : Pl K → Multiset ℂ) (a : ℕ) : Prop := ∃ E : Subfield ℂ, NumberField E ∧ ∀ᶠ v in cofinite, (∀ i, (polynomial α a v).coeff i ∈ E) ∧
  ∀ z ∈ (polynomial α a v).roots, IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q v) ^ a
variable (K ℓ) in
abbrev Adic (n : ℕ) : Type := GaloisRep K (PadicAlgCl ℓ) n
def IsCompatible (α : Pl K → Multiset ℂ) (d a : ℕ) : Prop := ∃ (E : Subfield ℂ) (f : Pl K → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (f v).map E.subtype = polynomial α a v) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (μ : E →+* PadicAlgCl ℓ), ∃ r : Adic K ℓ d, ∀ᶠ v in cofinite, HasPolynomial r v ((f v).map μ)
variable (ℓ) in
def IsAdic (α : Pl K → Multiset ℂ) (d a : ℕ) : Prop := ∃ (E : Subfield ℂ) (f : Pl K → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (f v).map E.subtype = polynomial α a v) ∧
  ∀ μ : E →+* PadicAlgCl ℓ, ∃ r : Adic K ℓ d, ∀ᶠ v in cofinite, HasPolynomial r v ((f v).map μ)
def Pure (β : Pl K → Multiset ℂ) : Prop := ∃ (α : Pl K → Multiset ℂ) (a : ℕ) (m : ℤ), IsWeil α a ∧ ∀ᶠ v in cofinite, polynomial α a v = monic ((β v).map ((q v : ℂ) ^ m * ·))
def weighted (w : ℤ) (a : Pl K → Multiset ℂ) (v : Pl K) : Multiset ℂ := (a v).map ((√(q v) : ℂ) ^ w * ·)
def EulerPole (b : Pl K → Multiset ℂ) (n : ℕ) : Prop := ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧ (∀ s : ℂ, 0 < s.re → F s = 0 → s.re = 1 / 2) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v => (eulerFactorPolynomial (b v) (qs v s))⁻¹) (F s / (s - 1) ^ n)
def HasPole (a : Pl K → Multiset ℂ) (n : ℕ) : Prop :=
  (∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ ≤ 1) ∧ ∀ b : Pl K → Multiset ℂ, b =ᶠ[cofinite] a → (∀ v, ∀ z ∈ b v, ‖z‖ ≤ 1) → EulerPole b n

def Unramified {k : Type} [Field k] (r : GaloisGroup K → GL (Fin n) k) : Prop := ∀ᶠ v in cofinite, ∃ f, HasPolynomial r v f
def HasRoots (j : PadicAlgCl ℓ ≃+* ℂ) (r : Adic K ℓ n) (β : Pl K → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, HasPolynomial r v ((monic (β v)).map (j.symm : ℂ →+* PadicAlgCl ℓ))
def PureOf (j : PadicAlgCl ℓ ≃+* ℂ) (r : Adic K ℓ n) (w : ℤ) (a : Pl K → Multiset ℂ) : Prop := (∀ᶠ v in cofinite, ∀ z ∈ a v, ‖z‖ = 1) ∧ HasRoots j r (weighted w a)
variable (ℓ) in
def cycloChar (σ : GaloisGroup K) : PadicAlgCl ℓ := algebraMap ℚ_[ℓ] _ ((cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).val : ℚ_[ℓ])
def IsTateTwist (m : ℤ) (s t : Adic K ℓ n) : Prop := ∀ σ, (t σ).val = cycloChar ℓ σ ^ m • (s σ).val
def tateRank (r : Adic K ℓ n) (w : ℤ) : ℕ :=
  if Even w then Set.finrank (PadicAlgCl ℓ) {x : Fin n → PadicAlgCl ℓ | ∀ σ, (r σ).val *ᵥ x = cycloChar ℓ σ ^ (w / 2) • x} else 0

variable (K ℓ) in
structure GaloisSide : Prop where
  family (E : Type) [Field E] [NumberField E] (n B b : ℕ) (t : Pl K → 𝓞 E) (r : (E →+* PadicAlgCl ℓ) → Adic K ℓ n) :
    (∀ μ, Unramified (r μ) ∧ ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ → (r μ σ).val.trace = μ (t v)) → (∀ᶠ v in cofinite, ∀ τ : E →+* ℂ, ‖τ (t v)‖ ≤ B * q v ^ b) →
    ∀ μ, Arithmetic (r μ)
  finite (n : ℕ) (r : Adic K ℓ n) : (Set.range r).Finite → Arithmetic r
  twist (n : ℕ) (m : ℤ) (r : Adic K ℓ n) : Arithmetic r → ∃ t, IsTateTwist m r t ∧ Arithmetic t
  subquotient (d n : ℕ) (r : Adic K ℓ d) (s : Adic K ℓ n) : Arithmetic s → Subquotient r s → Arithmetic r ∧ ∀ j w a, PureOf j s w a → ∃ a', PureOf j r w a'
  semisimple (n : ℕ) (r : Adic K ℓ n) : Arithmetic r →
    ∃ s : Adic K ℓ n, Semisimple (fun σ => (s σ).val) ∧ Arithmetic s ∧ ∀ σ, (s σ).val.charpoly = (r σ).val.charpoly
  sum (s : ℕ) (n : Fin s → ℕ) (u : ∀ i, Adic K ℓ (n i)) : (∀ i, Arithmetic (u i)) → ∃ r : Adic K ℓ (∑ i, n i), Arithmetic r ∧
    ((∀ i, Semisimple fun σ => (u i σ).val) → Semisimple fun σ => (r σ).val) ∧ ∀ σ, (r σ).val.trace = ∑ i, (u i σ).val.trace
  tensor (d n : ℕ) (r : Adic K ℓ d) (s : Adic K ℓ n) : Arithmetic r → Arithmetic s →
    ∃ t : Adic K ℓ (d * n), (∀ σ, (t σ).val = reindex finProdFinEquiv finProdFinEquiv ((r σ).val ⊗ₖ (s σ).val)) ∧ Arithmetic t
  dual (n : ℕ) (r : Adic K ℓ n) : Arithmetic r → ∃ t : Adic K ℓ n, (∀ σ, (t σ).val = (r σ⁻¹).valᵀ) ∧ Arithmetic t
  restriction (E : Type) [Field E] [NumberField E] [Algebra K E] (ψ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure E) (n : ℕ) (r : Adic K ℓ n) (s : Adic E ℓ n) :
    (∀ (σ : GaloisGroup K) (τ : GaloisGroup E), (∀ x, ψ (σ x) = τ (ψ x)) → s τ = r σ) → (Arithmetic s ↔ Arithmetic r)
  unique (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r r' : Adic K ℓ d) (β) : Semisimple (fun σ => (r σ).val) → Semisimple (fun σ => (r' σ).val) →
    HasRoots j r β → HasRoots j r' β → Isomorphic r r'
  pure (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r : Adic K ℓ d) : Arithmetic r → Simple (fun σ => (r σ).val) → ∃ w a, PureOf j r w a
  zeros (j : PadicAlgCl ℓ ≃+* ℂ) (d : ℕ) (r : Adic K ℓ d) (w a) : Arithmetic r → PureOf j r w a →
    ∃ n, HasPole a n ∧ tateRank r w ≤ n ∧ (Semisimple (fun σ => (r σ).val) ∨ Odd w → n = tateRank r w)

structure Free : Prop where
  galois (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : GaloisSide K ℓ

def Algebraic (P : Isobaric K) (a : ℕ) : Prop := ∀ τ, OfWeight a (P.exponents τ)
def IsAlgebraic (α : Pl K → Multiset ℂ) (d a : ℕ) : Prop := ∃ P : Isobaric K, P.rank = d ∧ Algebraic P a ∧ P.roots =ᶠ[cofinite] α
def rank (P : Shifted K) : ℕ := (P.map (·.1.n)).sum
def shifted (P : Isobaric K) (x : ℝ) : Shifted K := P.map fun π => (π, x)

variable (K) in
structure Weak : Prop where
  normalisation (π : CuspidalRep K) (x : ℝ) : IsLAlgebraic₂ {(π, x)} ↔ ∃ (a : ℕ) (m : ℤ), Algebraic {π} a ∧ -x = m + a / 2
  compatible (α : Pl K → Multiset ℂ) (d a : ℕ) : IsAlgebraic α d a ↔ IsWeil α a ∧ IsCompatible α d a
  onePrime (α : Pl K → Multiset ℂ) (d a ℓ : ℕ) [Fact ℓ.Prime] : IsAlgebraic α d a ↔ IsWeil α a ∧ IsAdic ℓ α d a
  conjugates (P : Isobaric K) (a : ℕ) (σ : ℂ →+* ℂ) : Algebraic P a →
    ∃ Q : Isobaric K, Q.rank = P.rank ∧ Algebraic Q a ∧ ∀ᶠ v in cofinite, polynomial Q.roots a v = (polynomial P.roots a v).map σ
  riemann (α : Pl K → Multiset ℂ) (d a ℓ : ℕ) [Fact ℓ.Prime] : IsWeil α a → IsAdic ℓ α d a →
    ∃ P : Isobaric K, P.rank = d ∧ Algebraic P a ∧ P.roots =ᶠ[cofinite] α ∧ ∃ μ T Λ, IsCompletion P μ T Λ
  pure (y : CuspidalRep K × ℝ) : IsLAlgebraic₂ {y} → Pure (Shifted.roots {y})
  members (P Q : Shifted K) : P.roots =ᶠ[cofinite] Q.roots → P = Q

def Classes (j : PadicAlgCl ℓ ≃+* ℂ) (A : Shifted K → Prop) (B : Adic K ℓ n → Prop) : Prop :=
  ∃ e : {P : Shifted K // IsLAlgebraic₂ P ∧ rank P = n ∧ A P} ≃ Quot (fun r r' : {r // Arithmetic r ∧ B r} => Isomorphic r.1 r'.1), ∀ P r, e P = Quot.mk _ r ↔ Matches j r.1 P.1

structure IsFormOf (w : ℤ) (a : Pl K → Multiset ℂ) (P : Isobaric K) : Prop where
  roots : P.roots =ᶠ[cofinite] a
  algebraic : IsLAlgebraic₂ (shifted P (-(w : ℝ) / 2))
  pole : HasPole a (P.isobaricPoleOrder 0)
  completion (Q : Isobaric K) : Q ≤ P → ∃ μ Λ, IsCompletion Q μ (Multiset.replicate (Q.isobaricPoleOrder 0) 0) Λ
  constituents (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : ∃ u : ∀ π : CuspidalRep K, Adic K ℓ π.n,
    (∀ π ∈ P, Simple (fun σ => (u π σ).val) ∧ Arithmetic (u π) ∧ PureOf j (u π) w π.roots ∧ Isobaric.isobaricPoleOrder {π} 0 = tateRank (u π) w) ∧
    ∀ (d : ℕ) (r : Adic K ℓ d), PureOf j r w a → Matches j r (shifted P (-(w : ℝ) / 2)) ∧ d = P.rank ∧ (Simple (fun σ => (r σ).val) ↔ P.card = 1) ∧
      ∀ σ, (r σ).val.trace = (P.map fun π => (u π σ).val.trace).sum

variable (K) in
structure Bijection (j : PadicAlgCl ℓ ≃+* ℂ) : Prop where
  cuspidal (d : ℕ) : Classes (K := K) (n := d) j (fun P => P.card = 1) fun r => Simple fun σ => (r σ).val
  isobaric (d : ℕ) : Classes (K := K) (n := d) j (fun _ => True) fun r => Semisimple fun σ => (r σ).val
  dimension (d : ℕ) (r : Adic K ℓ d) (P : Shifted K) : Matches j r P → rank P = d
  integral (m d : ℕ) (V : GaloisRep K ℚ_[ℓ] d) : IntegralTraces m V → ∃! P : Shifted K, IsLAlgebraic₂ P ∧ rank P = d ∧
    ∀ᶠ v in cofinite, ∃ f, HasPolynomial V v f ∧ f.map (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) = monic (P.roots v)
  ontoRational (d : ℕ) (r : Adic K ℓ d) (β) : Pure β → HasRoots j r β → (∀ᶠ v in cofinite, ∃ f : Polynomial ℚ, f.map (algebraMap ℚ ℂ) = monic (β v)) →
    ∃ P : Shifted K, IsLAlgebraic₂ P ∧ rank P = d ∧ P.roots =ᶠ[cofinite] β
  form (d : ℕ) (r : Adic K ℓ d) (w a) : Arithmetic r → PureOf j r w a → ∃! P, IsFormOf w a P

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  weak : Weak K
  bijection (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : Bijection K j
  ontoPure (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (β : Pl K → Multiset ℂ) : Pure β → (∀ j : PadicAlgCl ℓ ≃+* ℂ, ∃ r : Adic K ℓ d, HasRoots j r β) →
    ∃ P : Shifted K, IsLAlgebraic₂ P ∧ rank P = d ∧ P.roots =ᶠ[cofinite] β

end GeneralLinearForms.MainStatements₂.Recip
