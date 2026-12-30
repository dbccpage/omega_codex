import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Defs

namespace FormsAsCovers.Infinity.True

open Tests

variable {P : Type} (T : Sheaves P) (K : ℝ)

structure HasNormsOnClassAndDivisor (z : P → ℝ) (Q : T.Ob → Prop) (b δ : ℝ) (ψ : T.Ob → ℝ) : Prop where
  additive : T.Additive (fun _ => True) ψ
  nonneg : 0 ≤ b ∧ 0 ≤ δ
  le {N : T.Ob} : Q N → |ψ N| ≤ b * T.mass N
  infinity {N : T.Ob} : Q N → T.LiesOn z N → |ψ N| ≤ δ * T.mass N

structure Layer (z G v : P → ℝ) (B : (P → ℝ) → T.Ob) (m c d : ℝ) : Prop where
  piece {u : P → ℝ} : 0 ≤ u → u ≤ v → T.Dom K⁻¹ u → T.LiesOn G (B u) ∧ T.Kills (K • u) (B u) ∧ T.mass (B u) ≤ m
  split {u w : P → ℝ} {ψ : T.Ob → ℝ} {b δ : ℝ} : 0 ≤ u → 0 ≤ w → u + w = v → T.Dom K⁻¹ u → T.Dom K⁻¹ w → HasNormsOnClassAndDivisor T z (T.LiesOn G) b δ ψ →
    |ψ (B v) - (ψ (B u) + ψ (T.twist u (B w)))| ≤ b * c + δ * d
  swap {u w : P → ℝ} {ψ : T.Ob → ℝ} {b δ : ℝ} : 0 ≤ u → 0 ≤ w → u + w ≤ v → T.Dom K⁻¹ u → T.Dom K⁻¹ w →
    HasNormsOnClassAndDivisor T z (fun N => T.LiesOn G N ∧ T.Kills (K • u) N ∧ T.Kills (K • w) N) b δ ψ →
    |ψ (T.twist w (B u)) - ψ (B u) - (ψ (T.twist u (B w)) - ψ (B w))| ≤ b * c + δ * d

structure Layered (C : ℕ → ℝ) : Prop where
  thin {A : P → ℝ} {M : T.Ob} : -A ∈ T.Nef → -A ⊔ 0 ∈ T.Nef → T.LiesOn A M → T.Built (fun N => Near.Inherits T M N ∧ T.Kills A N) (K * T.mass M) M
  flat {z A G : P → ℝ} {M : T.Ob} {R : ℝ} (n : ℕ) : z ∈ T.Nef → 0 ≤ z → G ≤ A → 2 ≤ R →
    (∀ j : ℕ, ∀ V ∈ ({A - (j : ℝ) • z, G ⊓ (A - (j : ℝ) • z)} : Set (P → ℝ)), -V ∈ T.Nef ∧ -V ⊔ 0 ∈ T.Nef) → T.Dom (C n)⁻¹ (A ⊔ 0) → T.Dom R z →
    (∀ j ≤ (4 : ℕ), T.Dom R ((A - (j : ℝ) • z) ⊔ 0)) → T.LiesOn G M →
    letI c := T.mass M / (n + 1) + C n * T.mass (T.cone (A ⊔ 0) M)
    ∃ B, Layer T K z (G ⊓ (A - z)) (A ⊔ 0) B (K * T.mass M) c (R ^ ⌈K⌉₊ * T.mass M) ∧
      ∀ φ a, HasNormsOnClassAndDivisor T z (T.LiesOn G) 1 a φ → |φ M - φ (B (A ⊔ 0))| ≤ K * a * T.mass M + c

end FormsAsCovers.Infinity.True
