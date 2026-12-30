import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.InteriorBetweenRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.FineSheaves.ValueThickness

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Fine

open GaussianFoundations GaussianFoundations.Galois Grand Grand.Limit Summit.Robustness.Bridge Summit.Robustness.Middle
open scoped Grand.Volume

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d}
  [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T : ℚ} {m : NNReal} (D : Input E T m)

def depth (j : Bool) (a t : ℚ) (b : E.β) := E.T.G ((D.ambient b).im (c.Θ a) ((D.ambient b).Γ t)) (D.lim (D.Z j (t + a)) b)

theorem depth_le {ϑ j a t t' b x y} (h : E.HasUnits ϑ) (pos : 0 ≤ a)
    (key : ∀ᶠ q in E.T.𝒰, letI ℓ t := E.T.ℓ q (D.turned ϑ a t b q) (D.Z j (t + a) b q); ℓ t ≤ x ∧ ℓ t ≤ ℓ t' + y) : depth D j a t b ≤ x ∧ depth D j a t b ≤ depth D j a t' b + y := by
  simp only [depth, D.len_turned h pos]
  exact ⟨ultralimit_le (key.mono fun _ => And.left), le_of_tendsto_of_tendsto (tendsto_ultralimit₂ ..) ((tendsto_ultralimit₂ ..).add_const y) (key.mono fun _ => And.right)⟩

end FormsAsCovers.Summit.Far.Fine

namespace FormsAsCovers.Summit.Robustness.Covers.Setting.IsClose

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n}
  [Consts (Legs 𝔠) X.self.Fn] {N k : ℕ} {distant : Bool} {E : Middle.Scene 𝔠 X N distant} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {𝓣 : Finset ℚ} {ε : ℝ}
  {A : Setting E H c T k 𝓣 ε} {W : ∀ q, Window (A.g q) c.T} {ϑ : ℕ → P → ℝ} {K : ℕ} {w x ξ Λ δ : ℝ} {j : Bool} {a t t' : ℚ} (h : A.IsClose W ϑ K w x ξ)
  (flat : Robustness.Fine.IsPlateau E.T.𝒰 (A.cover W j) K Λ δ w 0 a x) (a0 : 0 ≤ a) (mem : w + A.x ≤ t ∧ (t + a : ℝ) ≤ K - 1) (γ : 𝔖) (b : E.window)
include h flat a0 mem

set_option maxHeartbeats 800000 in
theorem slack_le : Far.Fine.slack (A.input γ) ϑ j b.1 a t ((t : ℝ) • E.Q A.j₀) ≤ .ofReal δ + 2 * .ofReal c.η := by
  rify at a0
  refine ultralimit_le ?_
  filter_upwards [A.eventually_isLargeIndexLevel, h.plateau b flat a0 le_rfl mem.1 mem.2 ⟨le_rfl, le_add_of_nonneg_right (h.offset.1.trans h.offset.2)⟩ (by linarith only [mem.2, h.range])] with q l ⟨one, _⟩
  have near := h.near (t := t + a) j b (by push_cast; linarith only [mem.1, a0]) (by push_cast; exact mem.2) l
  rw [Rat.cast_add, h.kernel_eq j b (by linarith only [mem.1, a0, h.low, c.mem.1]) (by linarith only [mem.2, h.range])] at near
  have key := (Rk.triangle ..).trans (add_le_add one ((Rk.sup_sup ..).trans ((add_le_add (Rk.self _).le near).trans (zero_add _).le)))
  rw [sup_comm, ← Rk_site γ, OrderIso.map_sup] at key
  simp only [Middle.Input.turned, A.input_Γ, A.input_Z, A.eqQ q]; exact key

set_option maxHeartbeats 800000 in
theorem interior_le (mem' : w + A.x ≤ t' ∧ (t' + a : ℝ) ≤ K - 1) : Far.Fine.depth (A.input γ) j a t b.1 ≤ .ofReal Λ + 2 * .ofReal c.η ∧
    Far.Fine.depth (A.input γ) j a t b.1 ≤ Far.Fine.depth (A.input γ) j a t' b.1 + (.ofReal (Λ * |(t - t' : ℝ)| + δ) + 2 * .ofReal c.η) := by
  refine Far.Fine.depth_le (A.input γ) (ϑ := ϑ) ⟨h.units.1, h.units.2⟩ a0 ?_
  rify at a0
  have := h.low; have := c.mem.1; have := mem.1; have := mem'.1
  filter_upwards [A.eventually_isLargeIndexLevel, flat (h.isCell j b 1 0 t a mem.1 mem.2 a0 le_rfl) (h.isCell j b 0 1 t' a mem'.1 mem'.2 a0 le_rfl) (abs_nonneg _) (.of_forall (dom b t t' a))]
    with q l ⟨one, two, _⟩
  suffices letI ℓ t := Rk (A.turned ϑ a t b q) (A.sub j (t + a) (A.level b) q)
      ℓ t ≤ .ofReal Λ + 2 * .ofReal c.η ∧ ℓ t ≤ ℓ t' + (.ofReal (Λ * |(t - t' : ℝ)| + δ) + 2 * .ofReal c.η) by
    simp only [← Rk_site γ (A.turned ..)] at this; simp only [Middle.Input.turned, A.input_Γ, A.input_Z]; exact this
  have near := h.near (t := t + a) j b (by push_cast; linarith only [mem.1, a0]) (by push_cast; exact mem.2) l
  have up := h.sub_le (t := t' + a) j b (by push_cast; linarith only [mem'.1, a0, h.low, c.mem.1]) l
  simp only [Rat.cast_add (α := ℝ)] at near up
  have key := (Rk.triangle ..).trans (add_le_add (Rk.mono_left (h.turned_mem (t := t) b (by linarith only [mem.1, h.low, c.mem.1]) l a).2) near)
  exact ⟨key.trans (add_le_add_left one _), key.trans ((add_le_add_left (two.trans (add_le_add_left
    (Rk.mono (h.turned_mem b (by linarith only [mem'.1, h.low, c.mem.1]) l a).1 up) _)) _).trans (add_assoc ..).le)⟩

end FormsAsCovers.Summit.Robustness.Covers.Setting.IsClose
