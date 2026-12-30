import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NormAndTrace
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.NonOrdinaryPoint

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

structure UnitRootTestData (ka K k : Type) [Field ka] [Field K] [Algebra ka K] [Field k] where
  (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka) (pi : B.HPlace ka K → Kˣ) (Z : Finset (B.HPlace ka K)) (z a₀ : B.HPlace ka K)
  (θ : K →+* HahnSeries ℚ k) (δ m : ℕ) (e : Fin m → K) (χ : Ide ka K →* kˣ)
section
variable {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R]
def UnitRootTestData.s : ℕ := T.δ * (Nat.card ka - 1) - 1
def UnitRootTestData.IsBoundedTestData (p b : ℕ) : Prop := B.IsFunField ka K ∧ WeilDifferentialData ka K T.g T.K0 T.om ∧ (∀ V, B.IsUnif V (T.pi V : K)) ∧ T.z ∈ T.Z ∧ T.a₀ ∉ T.Z ∧ (∀ x ∈ insert T.a₀ T.Z, x.deg = 1 ∧ T.K0 x = 0) ∧
  T.θ (T.pi T.z) = HahnSeries.single 1 1 ∧ (∀ c, T.θ (algebraMap ka K c) = HahnSeries.C (algebraMap ka k c)) ∧ (∀ w ∈ T.z.1, 0 ≤ (T.θ w).orderTop) ∧
  LinearIndependent ka T.e ∧ Submodule.span ka (Set.range T.e) = B.LSp (Finsupp.single T.a₀ (T.s : ℤ)) ∧ IsHecke {T.z, T.a₀} T.χ ∧
  (∀ u, IsLocU T.z u → (T.χ u : k) * (T.θ (ideleComponentFamily u T.z)).coeff 0 = 1) ∧ T.g ≤ b ∧ T.Z.card ≤ b ∧ ¬ p ^ b ∣ Nat.card (B.PicardZero ka K) ∧
  ∃ (t : K) (D : B.HDiv ka K), t ∈ B.LSp D ∧ 0 ≤ D ∧ D.deg ≤ b ∧ ∀ y : K, y ^ p ≠ t
def UnitRootTestData.NormOnePlusAtPlace (γ : Fin T.m → R) (x : B.HPlace ka K) : R := ∏ᶠ (σ : x.1 →+* k) (_ : IsLocalHom σ ∧ ∀ c, σ ⟨algebraMap ka K c, x.2.1 c⟩ = algebraMap ka k c),
  (1 + ∑ i, (if h : T.e i ∈ x.1 then σ ⟨T.e i, h⟩ else 0) • γ i)
def UnitRootTestData.EffectiveDivisorCharacterSum (ρ : B.HPlace ka K → k) (γ : Fin T.m → R) (n : ℕ) : R := ∑ᶠ (D : B.HDiv ka K) (_ : 0 ≤ D ∧ D.deg = n ∧ ∀ x ∈ insert T.a₀ T.Z, D x = 0),
  ∏ x ∈ D.support, ((ρ x * T.χ (piE T.pi (Finsupp.single x 1))) • T.NormOnePlusAtPlace γ x) ^ (D x).toNat
def UnitRootTestData.XX (γ : Fin T.m → R) (μ : ℕ) (X : Ide ka K →* Rˣ) (Rp : ℕ → Finset (B.HDiv ka K)) : Prop := (∃ d ≥ 1, Ideal.span (Set.range γ) ^ (d + 1) = ⊥ ∧ T.s * d + 1 < μ) ∧
  (∀ x ∈ RaySubgroupOfDivisor (Finsupp.single T.a₀ (μ : ℤ) + Finsupp.single T.z 1), X x = 1) ∧ (∀ x, x ≠ T.z → x ≠ T.a₀ → (X (piE T.pi (Finsupp.single x 1)) : R) = (T.χ (piE T.pi (Finsupp.single x 1)) : k) • T.NormOnePlusAtPlace γ x) ∧
  ∀ N, (∀ D ∈ Rp N, D T.z = 0 ∧ D T.a₀ = 0 ∧ D.deg = N + T.g - 1) ∧ ∀ D : B.HDiv ka K, D.deg = N + T.g - 1 → ∃! D', D' ∈ Rp N ∧ D - D' ∈ B.Prin ka K
def UnitRootTestData.xi (μ N : ℕ) (D : B.HDiv ka K) (u : Ide ka K) (c : ka) : HahnSeries ℚ k := Classical.epsilon fun x => x ^ Nat.card ka ^ (μ + N - 1) =
  T.θ (∏ᶠ (w : K) (_ : w ∈ B.LSp (D + Finsupp.single T.a₀ (μ : ℤ)) ∧ algebraMap ka k (T.om (w • onF {T.a₀} u)) + algebraMap ka k c * (T.θ w).coeff 0 = 1), w)
def UnitRootTestData.y (Ψ : HahnSeries ℚ k →ₗ[k] k) (P μ : ℕ) (X : Ide ka K →* Rˣ) (Rp : ℕ → Finset (B.HDiv ka K)) (N : ℕ) : R := if (N : ℤ) ≤ T.g + 1 then 0 else
  ∑ D ∈ Rp N, ∑ᶠ u, ∑ᶠ c : kaˣ, (algebraMap ka k (c : ka) ^ (Nat.card ka - P) * Ψ (T.xi μ N D (unitIdeleRepresentative {T.a₀} μ u) c)) • (X (piE T.pi D * unitIdeleRepresentative {T.a₀} μ u) : R) ^ P
def UnitRootTestData.Tau (n : ℕ) (τ : Polynomial (MvPolynomial (Fin T.m) k)) : Prop := ∃ L : List (MvPolynomial (Fin T.m) k), L.length ≤ n ∧ τ = (L.map fun a => 1 - Polynomial.C a * Polynomial.X).prod ∧
  ∀ a ∈ L, (∃ c : k, ∃ x ∈ T.Z.erase T.z, a = c • T.NormOnePlusAtPlace MvPolynomial.X x) ∨ ∃ (c : k) (lam : K →ₗ[ka] ka), (∀ w ∈ B.LSp (Finsupp.single T.a₀ (T.s - 1 : ℤ)), lam w = 0) ∧
    a = ∑ i, (c * algebraMap ka k (lam (T.e i))) • MvPolynomial.X i
end
def ForAllFiniteConstantFields (p : ℕ) (P : ∀ (ka K k : Type) [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] (_ : ℕ), Prop) : Prop := ∀ (ka K k : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
  [Field k] [IsAlgClosed k] [Algebra ka k] [Algebra.IsAlgebraic ka k] (f : ℕ), Nat.card ka = p ^ f → P ka K k f
def TestDataUniformBound : Prop := ∀ p b : ℕ, p.Prime → ∃ C : ℕ, ∀ δ₁ : ℕ, ∃ f₀, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (ρ : Fin 2 → (Ide ka K →* kˣ)) (n : ℕ), f₀ ≤ f → T.IsBoundedTestData p b → C < T.δ → T.δ ≤ δ₁ →
  1 ≤ n → n ≤ b → (∀ i, IsHecke T.Z (ρ i) ∧ ∀ u, ρ i u ^ n = 1) → (∃ u D, IsIdDiv u D ∧ D.deg = 0 ∧ ρ 0 u ≠ ρ 1 u) → ∃ τ Θ a : Fin 2 → Polynomial (MvPolynomial (Fin T.m) k),
    (∀ i, T.Tau b (τ i) ∧ T.δ ≤ (Θ i).natDegree + C ∧ ∀ j, (τ i * Θ i).coeff j = T.EffectiveDivisorCharacterSum (fun x => ρ i (piE T.pi (Finsupp.single x 1))) MvPolynomial.X j) ∧
    ∃ r, r ≠ 0 ∧ a 0 * Θ 0 + a 1 * Θ 1 = Polynomial.C r
def TestDataNonvanishing : Prop := ∀ (p b C : ℕ) (e : ℚ), p.Prime → 0 < e → e ≤ 1 → ∃ δ₁ f₀ : ℕ, ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ T₀ : UnitRootTestData ka K k, f₀ ≤ f → T₀.IsBoundedTestData p b → ∃ (δ m : ℕ) (ε : Fin m → K), C < δ ∧ δ ≤ δ₁ ∧
  ({T₀ with δ := δ, m := m, e := ε} : UnitRootTestData ka K k).IsBoundedTestData p b ∧ ∃ i, 0 < i ∧ i < f ∧ ∀ Ψ τ, OrP p f e Ψ → ({T₀ with δ := δ, m := m, e := ε} : UnitRootTestData ka K k).Tau (2 * b) τ →
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (γ : Fin m → R) (μ : ℕ) (X : Ide ka K →* Rˣ), ∃ Rp, ∃ N > C, ({T₀ with δ := δ, m := m, e := ε} : UnitRootTestData ka K k).XX γ μ X Rp ∧
      ∑ c ∈ Finset.HasAntidiagonal.antidiagonal N, MvPolynomial.aeval γ (τ.coeff c.1) ^ p ^ i * ({T₀ with δ := δ, m := m, e := ε} : UnitRootTestData ka K k).y Ψ (p ^ i) μ X Rp c.2 ≠ 0
def TestDataRecurrenceBound : Prop := ∀ b : ℕ, ∃ C : ℕ, EulerProductAndPowerSums.ForallFiniteResidueDomain fun p O _ π => ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ (T : UnitRootTestData ka K k) (l : ℕ) [Fact l.Prime] (d : AD l ka K) S (A : Subring (EllAdicAlgClosure l)) (ι : A →+* O) (t : B.HPlace ka K → A)
  (ψ₀ : AddChar ka A) (ψ : AddChar ka O) (r₀ : O →+* k) α U (n kk io i : ℕ) (g : O) (e : ℚ) Ψ hb (ρ : B.HPlace ka K → k), T.IsBoundedTestData p b → d.g = T.g ∧ d.K0 = T.K0 ∧ d.om = T.om ∧ d.pi = T.pi → OkZ d S (fun x => t x) → S ⊆ T.Z → InvZ d S n → n ≤ b → 1 ≤ kk → kk ≤ b →
  (∀ c, (ψ₀ c : EllAdicAlgClosure l) = d.ψ c ∧ ι (ψ₀ c) = ψ c) → ψ ≠ 1 → r₀ π = 0 → (∀ c, ∃ x, r₀ x = algebraMap ka k c) → IsHeckePolynomialUnitRoot T.Z (fun x => ι (t x)) α → IsIdeleClassCharacterWithValues π T.Z α U → g ≠ 0 → π ∣ g → π * g ∣ (p : O) ^ (f - 1) →
  (∃ ex V, LcV T.z ex U V ∧ (∀ w, hS (ex w) = T.θ w) ∧ D1 r₀ ψ V kk g hb) → D2 p kk io hb Ψ → e ≤ 1 → OrP p f e Ψ → (∀ x ∈ T.Z.erase T.z, ∃ ex V, LcV x ex U V ∧ D1 r₀ ψ V b g fun _ _ => 0) →
  0 < i → i < f → (∀ x ∉ T.Z, ρ x ^ p ^ (io + i) * r₀ (α x) ^ 2 = 1) → C < T.δ → ∀ (R : Type) [CommRing R] [Algebra k R] (γ : Fin T.m → R) μ X Rp, T.XX γ μ X Rp → ∀ N > T.δ + C,
    ∑ c ∈ Finset.HasAntidiagonal.antidiagonal N, T.EffectiveDivisorCharacterSum ρ γ c.1 ^ p ^ i * T.y Ψ (p ^ i) μ X Rp c.2 = 0
def XEx : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ f => ∀ T : UnitRootTestData ka K k, T.IsBoundedTestData p b → 1 ≤ T.s → ∀ (R : Type) [CommRing R] [Algebra k R] (γ : Fin T.m → R) (μ : ℕ),
  ((∃ d ≥ 1, Ideal.span (Set.range γ) ^ (d + 1) = ⊥ ∧ T.s * d + 1 < μ) → ∃ X Rp, T.XX γ μ X Rp) ∧ ∀ (R' : Type) [CommRing R'] [Algebra k R'] (h : R →ₐ[k] R') μ' X X' Rp Rp' e Ψ i N,
    T.XX γ μ X Rp → T.XX (h ∘ γ) μ' X' Rp' → e ≤ 1 → OrP p f e Ψ → 0 < i → i < f → h (T.y Ψ (p ^ i) μ X Rp N) = T.y Ψ (p ^ i) μ' X' Rp' N
def TestDataMainReduction : Prop := Aut → V1N → CoeffConditionMonotoneInPlaces → CoeffConditionPassesToUnitRoot → UnitRootCharacterConclusion → LcE → NormTraceProperty → RamifiedAtNonOrdinaryPlace → D3 → InfiniteOrderUnitCharacterProperty → XEx → TestDataRecurrenceBound → TestDataUniformBound → TestDataNonvanishing → UnitRootAgreementAtNonOrdinary

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
