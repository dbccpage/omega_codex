import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit
open scoped NNReal Grand.Volume

variable {P : Type} [Divisors P] {d n N : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready Ω n}
  [Variety.Consts (Middle.Legs c.toSetup) X.self.Fn] {far : Bool} {E : Middle.Scene c.toSetup X N far} {T : ℚ} {m : ℝ≥0} {U : Middle.Input E T m}

variable (U) in
def WeighsForRank (σ : (∀ q, (E.L q).Mod) → ℝ) (ρ : ℕ → (∀ q, (E.L q).Mod) → ℝ) (K : ℕ) (Good : Bool → Prop) (v : Bool → ℝ) (cell : Set c.𝔾) (u a : ℚ) (ε C : ℝ) (t : Tolerance n Ω) : Prop :=
  ∀ j, Good j → ∀ (S : U.Sheet) (B), ∀ e ≥ ε, ∀ r > 0, Spreads S B j cell u a ε e r t →
    |σ (S.reading.mod E.terms B) - r * v j| ≤ r * (C * e) ∧ ∀ k ∈ Finset.Icc 1 K, ρ k (S.reading.mod E.terms B) ≤ r * e

theorem WeighsForRank.mono {σ ρ K K' Good v cell u x a b C t} (h : WeighsForRank U σ ρ K Good v cell u x a C t) (le : a ≤ b) (few : K' ≤ K) : WeighsForRank U σ ρ K' Good v cell u x b C t :=
  fun j good S B e l r z k => (h j good S B e (le.trans l) r z ⟨k.1, k.2, k.3, k.4, k.le.imp fun _ => .imp_right fun k σ s rank sum near =>
    k σ s rank (sum.trans le) fun g m M alike e o i => (near g m M alike e o i).trans le⟩).imp_right fun h k m => h k (Finset.Icc_subset_Icc_right few m)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
