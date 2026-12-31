import Gln.GaussianModel.AllRanks.TestFunctions.AdelicVectors

noncomputable section
namespace Grand.Ball
open MeasureTheory Filter Topology Set

structure IsHaarOn {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] (H : AddSubgroup G) (m : Measure G) : Prop where
  isClosed : IsClosed (H : Set G)
  finite : IsFiniteMeasureOnCompacts m
  ne_zero : m ≠ 0
  ae_mem : ∀ᵐ x ∂m, x ∈ H
  map_add : ∀ u ∈ H, m.map (u + ·) = m

variable {n : ℕ}

structure IsProfile (φ : (Fin n → 𝔸) → ℝ) : Prop where
  continuous : Continuous φ
  compact : HasCompactSupport φ
  nonneg (u) : 0 ≤ φ u

def gaussianDensity {ℓ : ℕ} (t : ℝ) (x : Euc (Fin ℓ)) : ℝ := (4 * Real.pi * t) ^ (-(ℓ : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

variable (n) in
structure Graph where
  ℓ : ℕ
  ℓ_pos : 0 < ℓ
  H : Submodule ℚ (Euc (Fin ℓ) × (Fin n → 𝔸))
  eq_zero {x} : (x, 0) ∈ H → x = 0
  m : Measure (Euc (Fin ℓ) × (Fin n → 𝔸))
  haar : IsHaarOn H.toAddSubgroup m
  modulus {k : ℚ} : k ≠ 0 → m.map (k • ·) = ENNReal.ofReal (|(k : ℝ)| ^ (2 - ℓ : ℤ)) • m

def Graph.μ (γ : Graph n) (t : ℝ) : Measure (Fin n → 𝔸) := (γ.m.withDensity fun z => .ofReal (gaussianDensity t z.1)).map Prod.snd

def between (μ : ℝ → Measure (Fin n → 𝔸)) (s t : ℝ) : Measure (Fin n → 𝔸) := (volume.restrict (Ioc s t)).bind μ

variable (n) in
structure Radii where
  green : ℝ → ℝ → Measure (Fin n → 𝔸)
  finite (s t) : IsFiniteMeasureOnCompacts (green s t)
  green_add {r s t} : r ≤ s → s ≤ t → green r s + green s t = green r t
  green_eq_zero {s t} : t ≤ s → green s t = 0
  length : ∃ φ, IsProfile φ ∧ 0 < φ 0 ∧ ∀ s t, s ≤ t → ∫ u, φ u ∂green s t = t - s
  le_length {K} : IsCompact K → ∃ C, ∀ s t u, green s t ((u + ·) ⁻¹' K) ≤ .ofReal (C * (t - s))
  length_le {U} : U ∈ 𝓝 0 → ∃ c > 0, ∀ s t, .ofReal (c * (t - s)) ≤ green s t U
  posDef {φ : (Fin n → 𝔸) → ℝ} (s t) : Continuous φ → HasCompactSupport φ → 0 ≤ ∫ u, (∫ v, φ (u + v) * φ v) ∂green s t
  balls : Set ℝ
  group {r} : r ∈ balls → ∃ H : AddSubgroup (Fin n → 𝔸), (∀ s, ∀ᵐ u ∂green s r, u ∈ H) ∧ ∀ u ∈ H, ∀ s t, r ≤ s → (green s t).map (u + ·) = green s t
  free {u} : (∀ s t, (green s t).map (u + ·) = green s t) → u = 0
  act : ℚˣ → ℝ → ℝ
  act_one (r) : act 1 r = r
  act_neg (r) : act (-1) r = r
  act_mul (k l r) : act (k * l) r = act k (act l r)
  act_mono (k) : StrictMono (act k)
  act_add {k l m : ℚˣ} {r} : r ∈ balls → (k + l : ℚ) = m → act m r ≤ max (act k r) (act l r)
  green_act (k : ℚˣ) (s t) : (green s t).map ((k : ℚ) • ·) = green (act k s) (act k t)
  gap {r} : r ∉ balls → ∃ (γ : Graph n) (τ : ℝ → ℝ), StrictMonoOn τ (Ioi 0) ∧ τ '' Ioi 0 = {s | Disjoint (uIcc r s) balls} ∧
    (∀ k : ℚˣ, ∀ t > 0, act k (τ t) = τ ((k : ℚ) ^ 2 * t)) ∧ ∀ s > 0, ∀ t > 0, green (τ s) (τ t) = between γ.μ s t
  dense {U} : IsOpen U → U.Nonempty → ∀ s, ∃ t, green s t U ≠ 0

end Grand.Ball
