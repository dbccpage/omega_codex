import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Growth.WhittakerTestVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.ConverseTheoremPreliminaries (IsWhittakerTypeWeight)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass Ofs)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

structure Weight (S : Finset (Pl k)) (ε : ℝ) (𝒜 : G k n → ℂ) : Prop where
  cont : Continuous 𝒜
  one : 𝒜 1 = 1
  dep : ∀ g h, glInfiniteComponent g = glInfiniteComponent h → (∀ v ∈ S, gv v g = gv v h) → 𝒜 g = 𝒜 h
  eqv : ∀ y h, Uni y → IsTrivialOff S y → 𝒜 (y * h) = psi (sup 0 y) * 𝒜 h
  supp : ∃ K, IsCompact K ∧ ∀ h, IsTrivialOff S h → 𝒜 h ≠ 0 → ∃ y, ∃ σ ∈ K, ∃ r : ℝ, Uni y ∧ IsTrivialOff S y ∧ h = y * σ ∧ ‖(glInfiniteComponent σ).val - 1‖ ≤ ε ∧
    (∀ v, ‖(gv v σ).val.det‖ = 1) ∧ 0 ≤ r ∧ 𝒜 σ = r
  split : ∃ B a, IsUnipotentBump ε B ∧ IsWhittakerTypeWeight S 1 a ∧ ∀ h, 𝒜 h = B (glInfiniteComponent h) * a h
def Spherical (v : Pl k) (a : Multiset ℂ) (W : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := ∀ ϖ, Unif v ϖ → ∃ s, Pieri a s ∧ s 0 = 1 ∧
  ∀ y l, ∀ κ ∈ KO v n, Uni y → W (y * dg (fun j => ϖ ^ l j) * κ) = psi (ev v (sup 0 y)) * (s l / (√(q v) : ℂ) ^ twoRhoPairing l)

variable [AdeleTopologyProperties k]
structure Shape (S : Finset (Pl k)) (𝒜 : G k m → ℂ) (W : ∀ v : Pl k, Multiset ℂ → GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (α : Sys k) (φ : AdelicBoundedContinuous k (m + 1)) : Prop where
  sm : IsSmoothVector₃ φ
  mem : ∃ η, IsChar η ∧ In η S α φ
  sph : ∀ v ∉ S, (∀ z ∈ α v, ‖z‖ = 1) ∧ Spherical v (α v) (W v (α v))
  on : ∀ h g, IsTrivialOff S h → glInfiniteComponent g = 1 → Ofs S g → co 1 0 φ (up m.le_succ h * g) = 𝒜 h * co 1 0 φ g
  off : ∀ g, glInfiniteComponent g = 1 → Ofs S g → co 1 0 φ g = co 1 0 φ 1 * ∏ᶠ v : {v // v ∉ S}, W v (α v) (gv v g)
  all : ∀ h, co 1 0 φ (up m.le_succ h) = co 1 0 φ 1 * 𝒜 h * ∏ᶠ v : {v // v ∉ S}, W v (α v) (up m.le_succ (gv v h))
def Size (S : Finset (Pl k)) (Q : ℕ → ℝ) (φ : AdelicBoundedContinuous k (m + 1)) : Prop := ∃ M, IsModulus₂ S M ∧ Lev Set.univ M φ ∧
  ∀ r, Real.exp (-ln M) ≤ Q r ∧ IsSobolevNormLe r 1 (Q r) φ ∧ 1 ≤ Q r * ‖co 1 0 φ 1‖
def Sharp (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ) (N : (Ad k)ˣ) (C : ℕ → ℝ) (φ : AdelicBoundedContinuous k (m + 1)) : Prop := (∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ φ (l σ)) ∧
  ∃ t, IsConductorIdele S a l t ∧ Real.exp (-ln t) = analyticConductor S a l 0 ∧ IsSmoothCuspidalOfLevel N t φ ∧ ∀ r, IsSobolevNormLe r (pinf t.val) (C r) φ

variable (k)
def TestVectorTheorem : Prop := Main.Unramified k → St_cond k ∧ ∀ (m : ℕ) (S : Finset (Pl k)), IsUnramifiedCharacterOff (1 : k) S → ∃ (b : ℕ) (N : (Ad k)ˣ) (W : _), IsModulus₂ S N ∧ ∀ ε > 0,
  ∃ (𝒜 : G k m → ℂ) (C : ℕ → ℝ), Weight S ε 𝒜 ∧ ∀ h φ₀ h₀ α, Par ⟨m + 1, h, φ₀, h₀⟩ S α → (∃ a l, Cond ⟨m + 1, h, φ₀, h₀⟩ S a l) ∧ ∀ a l, Cond ⟨m + 1, h, φ₀, h₀⟩ S a l →
    ∃ φ : AdelicBoundedContinuous k (m + 1), InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ ∧ Shape S 𝒜 W α φ ∧ Size S (fun r => C r * analyticConductor S a l 0 ^ (b + r)) φ ∧ Sharp S a l N C φ

end GeneralLinearForms.Growth.WhittakerTestVectors
