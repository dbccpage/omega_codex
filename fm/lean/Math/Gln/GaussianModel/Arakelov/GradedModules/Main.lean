import Gln.GaussianModel.Arakelov.GradedModules.Supports

namespace Arakelov.Layers
open Finset Arakelov.Graded Filter Topology
open QuaternionForms (Gauge)
open scoped ENNReal NNReal

class Multipliers (R : Type) [Ring R] : Prop where
  out : ∃ _ : Algebra GaussianVarieties.Qbar R, Theta.Multipliers R

instance (R : Type) [Ring R] [Algebra GaussianVarieties.Qbar R] [Theta.Multipliers R] : Multipliers R := ⟨_, ‹_›⟩

variable (R : Type) [Ring R] [Multipliers R] (r w : ℕ)

theorem exists_index : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r) (ρ : x.Room R)
    (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) (c : G →₀ ℝ) (s : Set G) (α : ℝ≥0), x.IsRegular → ρ.Closed 𝒦 → ↑c.support ⊆ s → s ⊆ x.ball w →
    (∀ T ∈ x.torsion μ 𝒦 w, ‖T.count μ c 0‖ₑ ≤ α * T.size μ s) →
    ∃ ind, x.IsIndex μ 𝒦 n c (x.near n s) (C * c.sum fun _ t => ‖t‖ₑ) (C * α) ind :=
  have ⟨_, _⟩ := Multipliers.out (R := R); Inner.index R r w

theorem exists_supports : ∃ (n : ℕ) (C : ℝ≥0) (κ : Fin (r + 1) → ℝ), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G), x.IsRegular → ρ.Closed 𝒦 →
    (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∀ T ∈ x.torsion μ 𝒦 n, ∃ S : Option (Fin J) → 𝒜.Mod Λ,
    (∀ j, S j ∈ x.torsion μ 𝒦 (w + r)) ∧ (∀ j, (S (some j)).Kills .univ (D j) (s j)) ∧
    (∀ a ∈ x.ball w, T.len μ a = ∑ i, κ i * ∑ j, (S j).len μ (a + i.1 • x.unit)) ∧
    ∀ a ∈ x.ball (w + r), ∑ j, (S j).length μ a ≤ C * T.size μ (x.near n {a}) ∧
      (S none).length μ a ≤ C * ⨆ b ∈ x.near n {a}, μ (T.act (b - ∑ j, D j) b (∏ j, s j).1).range ⊥ :=
  have ⟨_, _⟩ := Multipliers.out (R := R); Inner.supports R r w

theorem count_le_of_kills : ∃ (n : ℕ) (C : ℝ≥0), ∀ {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} (x : 𝒜.Axes r)
    (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) {J : ℕ} (s : Fin J → Subring.center A) (D : Fin J → G) (c : G →₀ ℝ) (grid : Finset G) (α : ℝ≥0),
    x.IsRegular → ρ.Closed 𝒦 → (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j) → x.Narrow D → ∑ j, D j = 0 → ↑c.support ⊆ x.ball w → ↑grid ⊆ x.ball w →
    (∀ j, ∀ S ∈ x.torsion μ 𝒦 w, S.Kills .univ (D j) (s j) → ‖S.count μ c 0‖ₑ ≤ α * ∑ a ∈ grid, S.length μ a) →
    ∀ T ∈ x.torsion μ 𝒦 n, (∀ a ∈ x.ball n, Tendsto (fun k : ℕ => μ (T.act a a ((∏ j, s j).1 ^ k)).range ⊥) atTop (𝓝 0)) →
      ‖T.count μ c 0‖ₑ ≤ C * α * ∑ a ∈ grid, T.size μ (x.near n {a}) :=
  have ⟨_, _⟩ := Multipliers.out (R := R); Inner.count_le_of_tendsto R r w

theorem exists_pieces : ∃ (n : ℕ) (C : ℝ≥0) (κ : Fin (r + 1) → ℝ), ∀ {G A Λ ι : Type} [AddCommGroup G] [Ring A] [Ring Λ] [Fintype ι] {𝒜 : Graded G A}
    (x : 𝒜.Axes r) (ρ : x.Room R) (μ : Gauge Λ) (𝒦 : Set (𝒜.Mod Λ)) (s : ι → Subring.center A) (D : ι → G), x.IsRegular → ρ.Closed 𝒦 →
    (∀ j, (s j).1 ∈ 𝒜.deg (D j) ∧ ρ.copy (s j) = s j ∧ D j ∈ x.ball w) → ∀ {S T : 𝒜.Mod Λ} (φ : S.Hom T),
    S ∈ x.torsion μ 𝒦 n → T ∈ x.torsion μ 𝒦 n → ∃ P ∈ x.torsion μ 𝒦 (w + r), ∃ Q ∈ x.torsion μ 𝒦 (w + r),
    (∀ j, P.Kills .univ (D j) (s j) ∧ Q.Kills .univ (D j) (s j)) ∧ ∀ a ∈ x.ball w,
    ‖T.len μ a - S.len μ a - ∑ i, κ i * (Q.len μ (a + i.1 • x.unit) - P.len μ (a + i.1 • x.unit))‖ₑ ≤ C * ∑ j, ⨆ b ∈ x.near n {a},
      μ ((φ (b - D j)).ker.map (S.act _ b (s j))) ⊥ + μ (T.act (b - D j) b (s j)).range (φ b).range :=
  have ⟨_, _⟩ := Multipliers.out (R := R); Inner.pieces R r w

end Arakelov.Layers
