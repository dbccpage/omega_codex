import Gln.GaussianModel.Foundations.Flag.Main

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
universe v
variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L]

def Bdd (y : GaussianFoundations.Flag L) : Prop := ∃ a b, y.LawSupportedIn (Icc a b)

def moment (θ : ℝ) (y z : GaussianFoundations.Flag L) : ℝ := θ * ∫ p, exp ((p.1 - p.2) / θ) ∂joint y z

structure Fresh (P : L → Prop) (j : Map E L) : Prop where
  lat : IsLat P
  closed : IsClosed {A | P A}
  inf (a b) : j (a ⊓ b) = j a ⊓ j b
  indep {A} (e) : P A → rk (A ⊓ j e) = rk A * rk e

variable (E L) in
structure Tower where
  old : ℕ → L → Prop
  copy : ℕ → Map E L
  mono : Monotone old
  fresh : ∀ᶠ n in atTop, Fresh (old n) (copy n)
  mem (n e) : old (n + 1) (copy n e)

def Tower.stack [CompleteSpace L] (T : Tower E L) (w : ℕ → ℝ) (y : GaussianFoundations.Flag E) : ℕ → GaussianFoundations.Flag L
  | 0 => 0
  | n + 1 => T.stack w y n + (w n • y).map (T.copy n)

def flagInterpolation [CompleteSpace E] (u : ℝ) (R F : GaussianFoundations.Flag E) : GaussianFoundations.Flag E := (1 - u) • R + u • F

def PackingTheorem : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (q : ℕ) (M w₁ : ℝ), 10 ^ 4 ≤ M → log (Fintype.card ι) ≤ M → 0 < w₁ → ∃ w₀ > 0,
    ∀ (E L : Type v) [Lattice E] [BoundedOrder E] [RankLattice E] [CompleteSpace E] [Lattice L] [BoundedOrder L] [RankLattice L]
      [CompleteSpace L] (T : Tower E L) (R : GaussianFoundations.Flag E) (F : ι → GaussianFoundations.Flag E) (v H : ℝ), rk (⊤ : E) = 1 → rk (⊤ : L) = 1 →
      R.LawSupportedIn (Icc 0 1) → (∀ x, (F x).LawSupportedIn (Icc 0 1)) → (∀ x, (F x).mean = R.mean) →
      0 ≤ v → (∀ x, v - M⁻¹ ^ 30 ≤ d2 R (F x) ^ 2) →
      (∀ (w : ℕ → ℝ) n, (∀ j, w j = 0 ∨ w j ∈ Icc w₀ w₁) → ∃ J, Bdd J ∧ (∀ x, T.stack w (F x) n ≤ J) ∧
        moment 1 J (T.stack w R n) ≤ exp (H + v / 2 * ∑ j ∈ .range n, w j ^ 2)) →
      ∃ A : ℕ → Finset ι, (∀ i < q, (A i).Nonempty ∧ ∀ x ∈ A i, ∀ y ∈ A i,
          d2 (flagInterpolation ((i + 1) / (q + 2)) R (F x)) (flagInterpolation ((i + 1) / (q + 2)) R (F y)) ≤ M⁻¹) ∧
        (∑ i ∈ .range q, log (Fintype.card ι / (A i).card)) / (q + 2) ≤ H + 2 * q

end FiniteCoverTheory.Pack
