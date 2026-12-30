import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open EulerProductAndPowerSums Classical Pointwise

structure FrobeniusTraceFormulaData (R A : Type) [CommRing R] [CommRing A] [Algebra R A] where
  Q : ℕ
  y : Aˣ
  φ : A →ₐ[R] A
  ψ : A →ₗ[R] A
  k : ℕ → ℕ
  e : ∀ d, Fin (k d) → A

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A) (q : R)

def FrobeniusTraceFormulaData.F (d : ℕ) : Submodule R A := Submodule.span R (Set.range (D.e d)) ⊔ q • ⊤

def FrobeniusTraceFormulaData.u (r : ℕ) : A := (D.y : A) ^ (D.Q ^ r - 1) - 1

def FrobeniusTraceFormulaData.IsContractingFiltration : Prop := 2 ≤ D.Q ∧ D.φ D.y = (D.y : A) ^ D.Q ∧ (∀ a c, D.ψ (D.φ c * a) = c * D.ψ a) ∧
  (∀ i < D.Q, D.ψ ((D.y : A) ^ i) = if i = 0 then 1 else 0) ∧ Monotone (D.F q) ∧ (∀ a, ∃ d, a ∈ D.F q d) ∧
  (∀ d (c : Fin (D.k d) → R) a, ∑ i, c i • D.e d i = q • a → ∀ i, q ∣ c i) ∧
  (∀ f, ∃ c, ∀ d, ∀ a ∈ D.F q d, f * a ∈ D.F q (d + c)) ∧ (∃ c, ∀ d, ∀ a ∈ D.F q d, D.ψ a ∈ D.F q (d / 2 + c)) ∧
  ∀ r ≥ 1, (∀ a a', D.u r * a = q • a' → ∃ a'', a = q • a'') ∧ ∃ c, ∀ d a, D.u r * a ∈ D.F q d → a ∈ D.F q (d + c)

def FrobeniusTraceFormulaData.Mx (d : ℕ) (T : A → A) (M : Matrix (Fin (D.k d)) (Fin (D.k d)) R) : Prop :=
  ∀ j, ∃ a, T (D.e d j) = ∑ i, M i j • D.e d i + q • a

def FrobeniusTraceFormulaData.IsFixedPointSum (r : ℕ) (N : A → R) : Prop := ∃ (P : Type) (_ : Fintype P) (ev : A →ₐ[R] (P → R)) (σ : Equiv.Perm P),
  (∀ c : P → R, ∃ a, ∀ x, q ∣ ev a x - c x) ∧ (∀ a, (∀ x, q ∣ ev a x) ↔ ∃ a' a'', a = D.u r * a' + q • a'') ∧
  (∀ a x, ev ((D.φ ^ r) a) x = ev a (σ x)) ∧ ∀ f, N f = ∑ x ∈ Finset.univ.filter (fun x => σ x = x), ev f x

end

def FrobeniusTraceFormula₂ : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ q r N f, D.IsContractingFiltration q → 1 ≤ r → D.IsFixedPointSum q r N →
  ∃ d₀, ∀ d ≥ d₀, ∀ M, D.Mx q d (fun a => (D.ψ ^ r) (f * a)) M → q ∣ ((D.Q : R) ^ r - 1) * M.trace - N f

def FredholmDeterminantStabilises : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ q b, D.IsContractingFiltration q → ∃ d₀, ∀ d ≥ d₀,
  (∃ M, D.Mx q d (fun a => D.ψ (b * a)) M) ∧ ∀ d' ≥ d₀, ∀ M M', D.Mx q d (fun a => D.ψ (b * a)) M →
    D.Mx q d' (fun a => D.ψ (b * a)) M' → Polynomial.C q ∣ M.charpolyRev - M'.charpolyRev

def DeterminantTraceFormula : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ (π : R) b (N : ℕ → A → R) Λ,
  (∀ n j : ℕ, 1 ≤ j → ∃ n', ∀ x : R, π ^ n' ∣ j * x → π ^ n ∣ x) → (∀ n, D.IsContractingFiltration (π ^ n) ∧ ∀ r ≥ 1, D.IsFixedPointSum (π ^ n) r (N r)) →
  HasLogDerivativePowerSums Λ (fun r => N r (∏ i ∈ Finset.range r, (D.φ ^ i) b)) →
  ∀ n, ∃ d₀, ∀ d ≥ d₀, ∀ M, D.Mx (π ^ n) d (fun a => D.ψ (b * a)) M →
    PowerSeries.C (π ^ n) ∣ (M.charpolyRev : PowerSeries R) - Λ * PowerSeries.rescale (D.Q : R) (M.charpolyRev : PowerSeries R)

def FirstOrderMatrixIdentity : Prop := ∀ (R I J : Type) [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (K₀ : Matrix I I R)
  (W : Matrix I J R) (L : Matrix J I R) (n : R), K₀ * W = 0 → L * K₀ = 0 → L * W = n • 1 →
  ∃ g : R, ∀ (ε : R) (K₁ : Matrix I I R), ε ^ (Fintype.card J + 1) ∣
    n ^ (2 * Fintype.card J) * (K₀ + ε • K₁).det - g * ε ^ Fintype.card J * (L * K₁ * W).det

def DeterminantTraceFormulaOfParts : Prop := LogDerivativeLaws → FrobeniusTraceFormula₂ → FredholmDeterminantStabilises → DeterminantTraceFormula

def RegulatorLeadingTermFormula : Prop := ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A), ∀ (π ε δ ν : R) (b₀ b h c : A) (N : ℕ → A → R) Λ₀ Λ
  (J : Type) [Fintype J] [DecidableEq J] (W : J → A) (ℓ : J → (A →ₗ[R] R)),
  (∀ n j : ℕ, 1 ≤ j → ∃ n', ∀ x : R, π ^ n' ∣ j * x → π ^ n ∣ x) → (∀ n, D.IsContractingFiltration (π ^ n) ∧ ∀ r ≥ 1, D.IsFixedPointSum (π ^ n) r (N r)) →
  π ∣ (D.Q : R) → b = b₀ * (1 + ε • h + ε ^ 2 • c) →
  HasLogDerivativePowerSums Λ₀ (fun r => N r (∏ i ∈ Finset.range r, (D.φ ^ i) b₀)) → HasLogDerivativePowerSums Λ (fun r => N r (∏ i ∈ Finset.range r, (D.φ ^ i) b)) →
  (∀ j, D.ψ (b₀ * W j) = W j) → (∀ i a, ℓ i (D.ψ (b₀ * a)) = ℓ i a) → (∀ i j, ℓ i (W j) = if i = j then ν else 0) →
  Rst π Λ ∧ ∀ n, ∃ s₀, ∀ s ≥ s₀, ν ^ (2 * Fintype.card J) * ((PowerSeries.trunc s Λ).eval (1 + ε * δ) * (ν * δ) ^ Fintype.card J -
    (PowerSeries.trunc s Λ₀).eval (1 + ε * δ) * (Matrix.of fun i j => ℓ i (h * W j) + if i = j then ν * δ else 0).det) ∈
      Ideal.span {π ^ n, ε ^ (Fintype.card J + 1)}

section
variable (O : Type) [CommRing O] (M : ℕ)

abbrev Lo.R : Type := AdjoinRoot (Polynomial.X ^ M : Polynomial (Polynomial O))

def Lo.ι : AdjoinRoot (Polynomial.X ^ M : Polynomial O) →+* Lo.R O M :=
  AdjoinRoot.map Polynomial.C _ _ (by simp)

def Lo.δ : Lo.R O M := AdjoinRoot.of (Polynomial.X ^ M : Polynomial (Polynomial O)) (Polynomial.X : Polynomial O)

def Lo.ε : Lo.R O M := AdjoinRoot.root _

end

def Lo (O : Type) [CommRing O] (π : O) (M m : ℕ) (P : Polynomial O)
    (Λ : PowerSeries (AdjoinRoot (Polynomial.X ^ M : Polynomial O))) : Prop :=
  ∃ κ : O, κ ≠ 0 ∧ ∃ j : ℕ, ∀ n, ∃ s₀, ∀ s ≥ s₀,
    algebraMap O (Lo.R O M) κ * Lo.δ O M ^ j * ((PowerSeries.trunc s Λ).map (Lo.ι O M)).eval (1 + Lo.ε O M * Lo.δ O M) -
      Lo.δ O M ^ j * Lo.ε O M ^ m * AdjoinRoot.of (Polynomial.X ^ M : Polynomial (Polynomial O)) P ∈
    Ideal.span {algebraMap O (Lo.R O M) π ^ n, Lo.ε O M ^ (m + 1)}

def Lw : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (π : O) (M m m' : ℕ) P P' Λ Λ' D,
  Irreducible π → IsAdicComplete (Ideal.span {π}) O → m < M → m' < M → P ≠ 0 → P' ≠ 0 →
  Lo O π M m P Λ → Lo O π M m' P' Λ' → Rst (algebraMap O _ π) Λ → Rst (algebraMap O _ π) D → Λ' = Λ * D →
  ∃ κ : O, κ ≠ 0 ∧ P ∣ Polynomial.C κ * P'

def RegulatorTraceImplication : Prop := FredholmDeterminantStabilises → DeterminantTraceFormula → FirstOrderMatrixIdentity → RegulatorLeadingTermFormula



end TowerRegulators
end G
end PadicSections
