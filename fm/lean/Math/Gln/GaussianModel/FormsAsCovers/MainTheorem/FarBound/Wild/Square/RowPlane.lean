import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.SquareData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FreeCoverVolumes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Covers

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open scoped Grand.Volume
open scoped ENNReal
open Far.Halves (Order)
open Robustness.Whole (Net)

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {P₀ P : Type} [Divisors P₀] [Divisors P] {d₀ d : ℕ}
  [NeZero d] {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex} {e m : ℕ} {D Z : P → ℝ}

omit [NeZero d] in
theorem order_top (c : IsConvex D) : Order X d D := fun A a => ⟨X.vol (A + D), fun T one =>
  (Effective.vol_le ((Effective.of_convex (Divisors.smul_mem (sub_nonneg.2 one) a)).mono (le_of_eq (by module))) (Divisors.add_mem a (Divisors.smul_mem (by positivity) c))
    (Divisors.smul_mem (zero_le_one.trans one) (Divisors.add_mem a c))).trans ((X.vol_smul (Divisors.add_mem a c) (by positivity)).trans (mul_comm ..)).le⟩

omit [NeZero d] in
theorem order_of_le (o : Order X m Z) (c : IsConvex D) (k : IsConvex Z) {x : ℝ} (one : 1 ≤ x) (le : D ≤ x • Z) : Order X m D := fun A a => let ⟨C, h⟩ := o a
  ⟨C * x ^ m, fun T l => (Free.vol_mono X (Divisors.add_mem a (Divisors.smul_mem (by positivity) c)) (Divisors.add_mem a (Divisors.smul_mem (by positivity) k))
    (by rw [mul_smul]; gcongr)).trans ((h _ (one_le_mul_of_one_le_of_one_le l one)).trans_eq (by ring))⟩

variable (R : Net half Q H)

variable (e) in
structure Plane where
  rest : Deg H
  scale : Robustness.Whole.Level → ℝ
  eq (q) : R.ray q = rest + scale q • R.Z
  mem : rest.1 ∈ half.cone ∧ 0 ≤ rest.1
  large (q) : 1 ≤ scale q
  margin (i) : ∀ θ > (0 : ℝ), ∀ᶠ m in late, R.margin (i, m) ≤ θ * scale (i, m)
  covers : ∃ D, IsConvex D ∧ ∃ x ≥ (0 : ℝ), majorant ≤ π D + x • (rest + R.Z).1
  (other low : ℕ)
  [pos : NeZero low]
  dim : e + other + low = d
  base : Order X low R.Z
  one ⦃D : P₀ → ℝ⦄ : IsConvex D → Order X (e + low) (π D + R.Z)
  two : Order X (other + low) ↑(rest + R.Z)
  deg ⦃D : P₀ → ℝ⦄ : IsConvex D → ∃ A, IsConvex A ∧ π A ∈ Deg H ∧ D ≤ A
  big : ∃ j, π (Q j) ∈ Deg H ∧ IsConvex (Q j) ∧ ∃ v > 0, ∀ᶠ N : ℝ in atTop, v ≤ X.vol (π (Q j) + rest + N • R.Z) / N ^ low

namespace Plane

attribute [instance] pos

variable {R} (G : Plane e R)

abbrev row (b : ℝ × ℝ) (q : Robustness.Whole.Level) : Deg H := b.1 • G.rest + (b.2 * G.scale q) • R.Z

omit [NeZero d] in
theorem top (i) : Tendsto (G.scale ⟨i, ·⟩) late atTop := tendsto_atTop_mono' _ ((G.margin i 1 one_pos).mono (by simp)) (tendsto_natCast_atTop_atTop.comp (R.top i))

omit [NeZero d] in
theorem gap_mem {a b : ℝ × ℝ} (l : a ≤ b) (q) : (G.row b q - G.row a q).1 ∈ half.cone := Set.mem_of_eq_of_mem (by push_cast; module)
  (add_mem (half.cone.smul_mem (sub_nonneg.2 l.1) G.mem.1) (half.cone.smul_mem (mul_nonneg (sub_nonneg.2 l.2) (zero_le_one.trans (G.large q))) R.mem))

def Allows (𝓑 : Finset (ℝ × ℝ)) : Prop := G.other ≠ 0 ∨ ∀ b ∈ 𝓑, b.1 = b.2

theorem empty {𝓑} (h : G.Allows 𝓑) {a b : 𝓑} (no : ¬a.1 ≤ b.1) ⦃D⦄ (c : IsConvex D) (i) : ∀ᶠ m in late, X.self.secs (π D + ↑(G.row b (i, m) - G.row a (i, m))) = ⊥ := by
  obtain ⟨j, -, k, v, z, big⟩ := G.big
  obtain ⟨A, cv, mem, le⟩ := G.deg (Divisors.sup_mem c k)
  have add {A} (c : IsConvex A) {N : ℝ} (z : 0 ≤ N) := Divisors.add_mem (Divisors.add_mem (half.pull c) (half.convex G.mem.1)) (Divisors.smul_mem z (half.convex R.mem))
  filter_upwards [(G.top i).eventually (Far.Halves.eventually_sections_eq_bot (a := ⟨_, mem⟩) (b := b.1.1 - a.1.1) (x := b.1.2 - a.1.2) G.dim (half.convex R.mem) (half.convex G.mem.1)
    (half.pull cv) G.base (G.one cv) G.two ⟨v, z, (big.and (eventually_ge_atTop 0)).mono fun N ⟨l, z⟩ => l.trans (div_le_div_of_nonneg_right (Free.vol_mono X (add k z) (add cv z)
      (add_le_add (add_le_add (half.mono (le_sup_right.trans le)) le_rfl) le_rfl)) (by positivity))⟩
    (by rw [Prod.le_def] at no; obtain h | h := h; exacts [by grind, by grind [h _ a.2, h _ b.2]]))] with m zero
  refine bot_unique (le_trans (IsCleared.sections_le_of_le fun p => ?_) zero.le)
  have := half.mono (le_sup_left.trans le) p
  dsimp; linarith

abbrev rows {N : ℕ} (pos : 0 < N) {𝓑 : Finset (ℝ × ℝ)} (h : G.Allows 𝓑) (mem : ∀ t ∈ Finset.Icc 1 N, ((t : ℝ), (t : ℝ)) ∈ 𝓑) : R.Rows N where
  β := 𝓑
  base b := G.row b
  index t := ⟨_, mem t t.2⟩
  pos := pos
  eq t q := by rw [G.eq]; module
  order a b := (em (a.1 ≤ b.1)).imp G.gap_mem (G.empty h)

end Plane

end FormsAsCovers.Summit.Robustness.Covers
