import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.Defs
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
section D
variable {l : ℕ} [Fact l.Prime]
def Iso (σ : Au l) : Prop := ∀ z, ‖σ z‖ = ‖z‖
def IsCyclotomicKernelElement (k : FinitePadicSubfield l) (σ : Au l) : Prop := IsIsometryFixingField k σ ∧ chi σ = 1
def IsFixedByCyclotomicKernel₂ (z : ℂ_[l]) : Prop := ∀ σ : Au l, Iso σ → chi σ = 1 → σ z = z
def PadicCyclotomicLayer (l : ℕ) [Fact l.Prime] (N : ℕ) : IntermediateField ℚ_[l] ℂ_[l] :=
  IntermediateField.adjoin ℚ_[l] {z | z ^ l ^ N = 1}
def Pf (ρ : ℝ) (K : Set ℂ_[l]) : Prop := ∀ x ∈ K, ∃ y ∈ K, ‖x - y ^ l‖ ≤ ρ * ‖x‖
def EntriesNormLe₁₆ {m n : Type} (M : Matrix m n ℂ_[l]) (r : ℝ) : Prop := ∀ i j, ‖M i j‖ ≤ r
def IsCosetTransversal₃ (P Q : Au l → Prop) (T : Finset (Au l)) : Prop := (∀ τ ∈ T, P τ) ∧ ∀ σ, P σ → ∃! τ, τ ∈ T ∧ Q (τ⁻¹ * σ)
def Prj (γ : Au l) (N : ℕ) (L : ℝ) (R : ℂ_[l] → ℂ_[l]) : Prop := R 1 = 1 ∧ ∀ x, IsFixedByCyclotomicKernel₂ x → R x ∈ PadicCyclotomicLayer l N ∧
  (∀ y, IsFixedByCyclotomicKernel₂ y → ∀ a ∈ PadicCyclotomicLayer l N, R (a * x + y) = a * R x + R y) ∧ R (γ x) = γ (R x) ∧ ‖R x‖ ≤ L * ‖x‖ ∧
  ‖x - R x‖ ≤ L * ‖γ x - x‖ ∧ ∃ z, IsFixedByCyclotomicKernel₂ z ∧ R z = 0 ∧ x - R x = γ z - z
end D
def G0 : Prop := ∀ (l : ℕ) [Fact l.Prime], Nonempty (PruferCharEmbedding l) ∧
  (∀ (K : IntermediateField ℚ_[l] ℂ_[l]) (f : K →ₐ[ℚ_[l]] ℂ_[l]), Algebra.IsAlgebraic ℚ_[l] K →
    ∃ σ : Au l, Iso σ ∧ ∀ a : K, σ a = f a) ∧
  (∀ σ : Au l, Iso σ → (∀ a : ℚ_[l], σ (algebraMap _ _ a) = algebraMap _ _ a) ∧
    ∀ (m n : ℕ) (z : ℂ_[l]), z ^ l ^ m = 1 → ‖chi σ - n‖ ≤ ((l : ℝ) ^ m)⁻¹ → σ z = z ^ n) ∧
  (∀ N, FiniteDimensional ℚ_[l] (PadicCyclotomicLayer l N) ∧ ∀ σ : Au l, Iso σ →
    ((∀ a ∈ PadicCyclotomicLayer l N, σ a = a) ↔ ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹)) ∧
  ∀ k : FinitePadicSubfield l, ∃ k' : FinitePadicSubfield l, k.1 ≤ k'.1 ∧ (∀ σ : Au l, Iso σ → ∀ a ∈ k'.1, σ a ∈ k'.1) ∧
    ∃ T, IsCosetTransversal₃ Iso (IsIsometryFixingField k') T
def G1 : Prop := ∀ (l : ℕ) [Fact l.Prime],
  (∀ (N : ℕ) (z : ℂ_[l]), IsPrimitiveRoot z (l ^ (N + 1)) → ‖z - 1‖ = (l : ℝ) ^ (-(1 / ((l : ℝ) ^ N * (l - 1)))) ∧
    (∀ a ∈ PadicCyclotomicLayer l (N + 1), a ≠ 0 → ∃ i : ℤ, ‖a‖ = ‖z - 1‖ ^ i) ∧ Module.finrank ℚ_[l] (PadicCyclotomicLayer l (N + 1)) = l ^ N * (l - 1)) ∧
  (∀ u : ℤ_[l]ˣ, ∃ σ : Au l, Iso σ ∧ chi σ = zc u) ∧
  ∀ k : FinitePadicSubfield l, ∃ N : ℕ, ∀ σ : Au l, Iso σ → ‖chi σ - 1‖ ≤ ((l : ℝ) ^ N)⁻¹ → ∃ τ, IsIsometryFixingField k τ ∧ chi τ = chi σ
def AxLemma₄ : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ c : ℝ, ∀ K : IntermediateField ℚ_[l] ℂ_[l], Algebra.IsAlgebraic ℚ_[l] K →
  ∀ (x : ℂ_[l]) (Δ : ℝ), 0 < Δ → (∀ σ : Au l, Iso σ → (∀ a ∈ K, σ a = a) → ‖σ x - x‖ ≤ Δ) → ∃ y ∈ K, ‖x - y‖ ≤ c * Δ
def T1a : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Subfield ℂ_[l]) (ρ : ℝ), ρ < 1 → Pf ρ (K : Set ℂ_[l]) → Pf (l : ℝ)⁻¹ (K : Set ℂ_[l])
def PrimeToResidueDegreeExtension : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (N d : ℕ), PadicCyclotomicLayer l (N + 2) ≤ k.1 → ¬ l ∣ d →
  Module.finrank ℚ_[l] k.1 = d * Module.finrank ℚ_[l] (PadicCyclotomicLayer l (N + 2)) →
  ∀ x ∈ k.1, ∃ y ∈ k.1 ⊔ PadicCyclotomicLayer l (N + 3), ‖x - y ^ l‖ ≤ (l : ℝ) ^ (-(1 / 2 : ℝ)) * ‖x‖
def T1c : Prop := ∀ (l : ℕ) [Fact l.Prime] (L : Subfield ℂ_[l]) (τ : Au l), Iso τ → chi τ = 1 → (∀ z, z ^ l = 1 → z ∈ L) →
  (∀ x ∈ L, τ x ∈ L ∧ (τ ^ l) x = x) → (∃ x ∈ L, τ x ≠ x) → Pf (l : ℝ)⁻¹ {x | x ∈ L ∧ τ x = x} →
  (∃ ρ < 1, Pf ρ (L : Set ℂ_[l])) ∧ ∀ ε > (0 : ℝ), ∃ α ∈ L, ‖α‖ ≤ 1 + ε ∧ ∑ i ∈ Finset.range l, (τ ^ i) α = 1
def TateSenAlmostEtale : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (P : Subgroup (Au l)), (∀ σ ∈ P, Iso σ ∧ chi σ = 1) →
  (∀ σ, IsCyclotomicKernelElement k σ → σ ∈ P) → ∀ ε > (0 : ℝ), ∃ (T : Finset (Au l)) (α : ℂ_[l]), IsCosetTransversal₃ (· ∈ P) (IsCyclotomicKernelElement k) T ∧
    IsAlgebraic ℚ_[l] α ∧ (∀ σ, IsCyclotomicKernelElement k σ → σ α = α) ∧ ‖α‖ ≤ 1 + ε ∧ ∑ τ ∈ T, τ α = 1
def T2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (k : FinitePadicSubfield l) (U : Au l → Matrix n n ℂ_[l])
    (r r' : ℝ), Coc k U → 0 < r → r < r' → r' < 1 → (∀ σ, IsCyclotomicKernelElement k σ → EntriesNormLe₁₆ (U σ - 1) r) →
  ∃ B : Matrix n n ℂ_[l], EntriesNormLe₁₆ (B - 1) r' ∧ ∀ σ, IsCyclotomicKernelElement k σ → U σ * B.map σ = B
def T2a : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (x : ℂ_[l]) (r r' : ℝ), 0 ≤ r → r < r' →
  (∀ σ, IsCyclotomicKernelElement k σ → ‖σ x - x‖ ≤ r) → ∃ y, ‖x - y‖ ≤ r' ∧ ∀ σ, IsCyclotomicKernelElement k σ → σ y = y
def TateSenCyclotomicEstimate : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ), ρ < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : ℂ_[l],
  ∃ σ, IsIsometryFixingField k σ ∧ ‖chi σ - 1‖ ≤ ((l : ℝ) ^ n)⁻¹ ∧ ρ < ‖σ x - x - (chi σ - 1) / (l : ℂ_[l]) ^ n‖
def T3a : Prop := ∀ (l : ℕ) [Fact l.Prime] (ν M : ℕ) (γ : Au l) (z : ℂ_[l]), 2 ≤ ν → ν ≤ M → Iso γ →
    ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹ → IsPrimitiveRoot z (l ^ (M + 1)) →
  (∀ a ∈ PadicCyclotomicLayer l M, ‖γ a - a‖ ≤ ‖z - 1‖ ^ (l * (l ^ ν - 1)) * ‖a‖) ∧
  (∀ x ∈ PadicCyclotomicLayer l (M + 1), ∃ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) ∧ x = ∑ i ∈ Finset.range l, a i * z ^ i) ∧
  (∀ a : ℕ → ℂ_[l], (∀ i, a i ∈ PadicCyclotomicLayer l M) → ∀ j < l, ‖z - 1‖ ^ (l - 1) * ‖a j‖ ≤ ‖∑ i ∈ Finset.range l, a i * z ^ i‖) ∧
  ∀ i, 0 < i → i < l → ∀ a ∈ PadicCyclotomicLayer l M, (γ (a * z ^ i) / z ^ i ∈ PadicCyclotomicLayer l M ∧ ‖γ (a * z ^ i) - a * z ^ i‖ = ‖z - 1‖ ^ l ^ ν * ‖a‖) ∧
    ∃ b ∈ PadicCyclotomicLayer l M, γ (b * z ^ i) - b * z ^ i = a * z ^ i
def T3 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ν N : ℕ) (γ : Au l), 2 ≤ ν → ν ≤ N → Iso γ →
  ‖chi γ - 1‖ = ((l : ℝ) ^ ν)⁻¹ → ∃ R, Prj γ N ((l : ℝ) ^ (((l : ℝ) ^ ν + 2) / (l : ℝ) ^ N)) R
def T4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (γ : Au l) (N : ℕ) (L r : ℝ)
    (R : ℂ_[l] → ℂ_[l]), Iso γ → Prj γ N L R → 0 ≤ r → L ^ 3 * r < 1 →
  (∀ W : Matrix n n ℂ_[l], (∀ i j, IsFixedByCyclotomicKernel₂ (W i j)) → EntriesNormLe₁₆ (W - 1) r → ∃ B W₀ : Matrix n n ℂ_[l], (∀ i j, IsFixedByCyclotomicKernel₂ (B i j) ∧ W₀ i j ∈ PadicCyclotomicLayer l N) ∧
    EntriesNormLe₁₆ (B - 1) (L ^ 2 * r) ∧ EntriesNormLe₁₆ (W₀ - 1) (L * r) ∧ W * B.map γ = B * W₀) ∧
  ∀ P V V' : Matrix n n ℂ_[l], (∀ i j, IsFixedByCyclotomicKernel₂ (P i j) ∧ V i j ∈ PadicCyclotomicLayer l N ∧ V' i j ∈ PadicCyclotomicLayer l N) → EntriesNormLe₁₆ (V - 1) (L * r) →
    EntriesNormLe₁₆ (V' - 1) (L * r) → V * P.map γ = P * V' → ∀ i j, P i j ∈ PadicCyclotomicLayer l N
def T6 : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (D : Matrix n n ℂ_[l]),
  EntriesNormLe₁₆ D ((l : ℝ) ^ 2)⁻¹ → ∀ r, EntriesNormLe₁₆ D r → ∃ Λ : Matrix n n ℂ_[l], EntriesNormLe₁₆ (Λ - D) (r / l) ∧
    ∀ a : ℕ, EntriesNormLe₁₆ ((1 + D) ^ a - 1 - (a : ℂ_[l]) • Λ) (‖(a : ℂ_[l])‖ ^ 2)
def T7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (k : FinitePadicSubfield l) (K : ℝ)
    (V : Au l → Matrix n n ℂ_[l]) (v : n → ℂ_[l]),
  (∀ σ, IsIsometryFixingField k σ → (∀ i j, V σ i j ∈ k.1) ∧ EntriesNormLe₁₆ (V σ - 1) (K * ‖chi σ - 1‖) ∧ V σ *ᵥ (fun i => σ (v i)) = v) →
  ∀ i, IsAlgebraic ℚ_[l] (v i)
def SenUniformConstant (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) : Prop := ∃ K : ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n]
    (U : Au l → Matrix n n ℂ_[l]) (ε : ℝ), 0 < ε → ε ≤ 1 → Coc k U →
  (∀ σ, IsIsometryFixingField k σ → EntriesNormLe₁₆ (U σ - 1) ((l : ℝ) ^ (-ε))) → ∃ Θ, IsSen U Θ ∧ EntriesNormLe₁₆ Θ (K / ε)
def SenUniformCyclotomicCase : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ν : ℕ), 2 ≤ ν → k.1 = PadicCyclotomicLayer l ν → SenUniformConstant l k
def Bas : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), ∃ (k₀ k' : FinitePadicSubfield l) (ν : ℕ) (T : Finset (Au l)) (x : ℂ_[l]),
  2 ≤ ν ∧ k₀.1 = PadicCyclotomicLayer l ν ∧ k.1 ⊔ k₀.1 ≤ k'.1 ∧ IsCosetTransversal₃ (IsIsometryFixingField k₀) (IsIsometryFixingField k') T ∧ 1 ∈ T ∧ x ∈ k'.1 ∧ ‖x‖ ≤ 1 ∧
  (l : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ∏ τ ∈ T, ∏ τ' ∈ T.erase τ, ‖τ x - τ' x‖
def SU : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), SenUniformConstant l k
def SenF : Prop := ∀ (l : ℕ) [Fact l.Prime] (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (U : Au l → Matrix m m ℂ_[l]) (U' : Au l → Matrix n n ℂ_[l]) (Θ' : Matrix n n ℂ_[l]) (P : Matrix n m ℂ_[l]),
    IsSen U' Θ' → (HoldsOnOpenSubgroup₂ fun σ => P * U σ = U' σ * P.map σ) →
  (∀ Θ, IsSen U Θ → P * Θ = Θ' * P) ∧
  ∀ Q : Matrix m n ℂ_[l], Q * P = 1 → (HoldsOnOpenSubgroup₂ fun σ => Q * U' σ = U σ * Q.map σ) → IsSen U (Q * Θ' * P)
def SenR : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : Type) [Fintype n] [DecidableEq n] (U : Au l → Matrix n n ℂ_[l]),
  (∀ Θ, IsSen U Θ → IsSen (fun σ => !![(U σ).det]) !![Θ.trace] ∧
    ∀ d : ℤ, IsSen (fun σ => chi σ ^ d • U σ) (Θ + (d : ℂ_[l]) • 1)) ∧
  (∀ j : ℤ, HasPureHodgeTateWeight U j → IsSen U ((j : ℂ_[l]) • 1)) ∧
  ∀ k : FinitePadicSubfield l, Coc k U → (∃ Θ, IsSen U Θ) ∧ (∀ j : ℤ, IsSen U ((j : ℂ_[l]) • 1) → HasPureHodgeTateWeight U j) ∧
    ∀ Θ τ, IsSen U Θ → IsIsometryFixingField k τ → U τ * Θ.map τ = Θ * U τ
def Tate : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : ℤ) (y : ℂ_[l]), j ≠ 0 → (HoldsOnOpenSubgroup₂ fun σ => chi σ ^ j * σ y = y) → y = 0
def LevelLatticeBasis : Prop := ∀ (l r m : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) [Fintype {x : PruferNode l r // l ^ m • x = 0}],
  ∃ V : Matrix {x : PruferNode l r // l ^ m • x = 0} {x : PruferNode l r // l ^ m • x = 0} ℂ_[l], IsUnit V ∧ (∃ i, ∀ x, V x i = 1) ∧
    (∀ i, ∃ f, Lam E m ((l : ℝ) ^ (2 * r)) f ∧ ∀ x, V x i = f x.1) ∧ (∀ x i, V x i ∈ PadicCyclotomicLayer l m) ∧
    (∀ f, Lam E m 1 f → EntriesNormLe₁₆ (V⁻¹ * diagonal (fun x => f x.1 - f 0) * V) ((l : ℝ) ^ (-((l : ℝ) ^ m)⁻¹))) ∧
    ∀ σ : Au l, Iso σ → ‖chi σ - 1‖ < 1 → EntriesNormLe₁₆ (V⁻¹ * V.map σ - 1) ((l : ℝ) ^ (-((l : ℝ) ^ m)⁻¹))
def SenFam : Prop := ∀ (l r : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (n : Type) [Fintype n] [DecidableEq n]
    (U : Au l → PruferNode l r → Matrix n n ℂ_[l]), (∀ σ, IsIsometryFixingField k σ → ∀ i j, Bd E 1 fun x => U σ x i j) →
    (∀ x, Coc k fun σ => U σ x) →
  ∃ A : PruferNode l r → Matrix n n ℂ_[l], (∀ x, IsSen (fun σ => U σ x) (A x)) ∧ ∀ i j, HasGrowthOrder E 1 fun x => A x i j
end PadicSections.G.SectionDatumSenTheory
