import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ClassFormula
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.GreenSeries
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.AllowedCuspForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main

namespace FormsAsCovers.Summit.Exact
open Tests FormsAsCovers.Infinity FormsAsCovers.Infinity.True FormsAsCovers.Infinity.True.Single
open Grand.Limit (Divisors)
open FormsAsCovers.Near.Copy (whole isWhole)
variable {P : Type} [Divisors P]

structure Leaf (F : Norm.Setup (whole P)) (Z : (whole P).Convex) (τ V W : P → ℝ) (π : Near.Arch.Patches P) (N m : ℕ) (r : P → P) (Det : P → ℂ → ℝ → Prop) (full : Prop) where
  I : Type
  [finite : Fintype I]
  (y₀ η : ℝ)
  L : Polar.Labels (m + 2) P
  κ : I → L.Cell
  A : I → Norm.Atlas (m + 2) F.toFibre
  f : I → Capelli.Weights (m + 2)
  ω : I → Point (m + 2) → Norm.Jet (m + 2)
  pos : 0 < y₀
  atlas (c) : L.IsAtlas (A c) N (κ c) y₀
  same (c p) : (A c).At (r p) = (A c).At p
  label {c p x} : (A c).At p x → x ∈ (A c).Ω → Det p (detAt x) ‖yAt x‖
  charted : Charted Z τ V W y₀ η A
  tubed : IsFibreComponentAtlas A τ V W π (f ·)
  shape (c) : ∃ e, IsShape y₀ (A c) (f c) (ω c) e
  pointwise : Pointwise m F Z τ V W π (Follows A ω)
  greens (Good) : (∀ c, Enough (F := F) (m := m) Good (A c)) → HasGreenApproximation Good Z V W π (Freezes A ω)
  fixes (c) : ∀ γ ∈ (A c).Γ, Newton.Fixes γ (f c)
  uniform : ∀ c, IsUniform (A c)
  shifts : full → ∀ c, ∃ Δ, Expands (A c) (ω c) Δ ∧ ∀ {S}, Thom.Inside (A c) y₀ S → ∀ b ≠ 0, IsPart (A c) S (ω c) (Δ b) b

theorem exists_leaf {k N : ℕ} {I : Type} [Fintype I] {F : Norm.Setup (whole P)} {q Z τ V W D π K η μ y₀} (s : Sound q F Z τ V W D π K) (rank : 2 ≤ k) (py : 0 < y₀) (one : y₀ ≤ 1)
    {A : I → Norm.Atlas k F.toFibre} {g : I → Capelli.Weights k} (tubed : IsFibreComponentAtlas A τ V W π (g ·)) (slender : ∀ c, IsSlender (A c).At F.z τ V W y₀ η)
    (fit : ∀ c, True.Fit (A c) y₀) (narrow : ∀ c, IsNarrow (A c) Z.1) {L : Polar.Labels k P} {κ : I → _} (atlas : ∀ c, L.IsAtlas (A c) N (κ c) y₀) (three : 3 ≤ N)
    (cusp : ∀ c, Infinity.Exact.Cuspidal N μ (g c)) (free : (∀ e k, Capelli.NonResonant (μ e) k) ∨ ∀ c, ResonantSeries.Mild (Polar.congruence k N) (g c))
    {r : P → P} {Det : P → ℂ → ℝ → Prop} {full : Prop} (same : ∀ c p, (A c).At (r p) = (A c).At p) (label : ∀ {c p x}, (A c).At p x → x ∈ (A c).Ω → Det p (detAt x) ‖yAt x‖)
    (ready : ∀ c, IsUniform (A c) ∧ ∀ m (e : k = m + 2), full → IsReady (F := F) (e ▸ A c) N) :
    ∃ m, k = m + 2 ∧ ∃ leaf : Leaf F Z τ V W π N m r Det full, HEq leaf.L L ∧ ∀ {Z}, (∀ c, IsNarrow (A c) Z) → ∀ c, IsNarrow (leaf.A c) Z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' rank
  have fixes (c) : ∀ γ ∈ (A c).Γ, Newton.Fixes γ (g c) := (atlas c).group ▸ (cusp c).fixes
  have forms c : ∃ w, (∃ b, IsShape y₀ (A c) (g c) w b) ∧ (full → ∃ Δ, Expands (A c) w Δ ∧ ∀ {S}, Thom.Inside (A c) y₀ S → ∀ b ≠ 0, IsPart (A c) S w (Δ b) b) := by
    by_cases h : full
    · obtain ⟨w, Δ, a, b⟩ := Single.exists_shifts (fit c) py (ready c).1 ((ready c).2 m rfl h) (atlas c).group (atlas c) (cusp c) (free.imp_right (· c))
      exact ⟨w, a, fun _ => ⟨Δ, b⟩⟩
    exact Exists.imp (fun _ a => ⟨a, h.elim⟩) <| free.elim ((fit c).exists_shape py (cusp c).character · (fixes c) ((atlas c).group ▸ (cusp c).decays))
      fun mild => ResonantSeries.exists_shape (atlas c) (fit c) py (fixes c) ((atlas c).group ▸ mild c)
  choose w shape shifts using forms
  have real c x := True.Tubes.hasForm_imaginary (F := F) (A := A c) (x := x)
  exact ⟨m, rfl, ⟨I, y₀, η, L, κ, A, g, w, py, atlas, same, label,
    ⟨slender, fit, one, narrow, tubed.apart, fun {c _ _ _} a b => (Polar.Labels.Lies.unique three ((atlas c).labels ▸ a) ((atlas c).labels ▸ b)).base.1⟩, tubed, shape,
    tubed.pointwise isWhole one s.div.2 s.toRapid slender fit narrow shape real, fun _ enough => tubed.greens isWhole one s.div.2 s.toRapid enough slender fit narrow shape real,
    fixes, (ready · |>.1), fun h c => shifts c h⟩, .rfl, id⟩

open Filter Topology in
theorem eventually_ready {k : ℕ} (L : Polar.Labels k P) (rank : 2 ≤ k) : ∀ᶠ y₀ in 𝓝[>] 0, ∃ M ≠ 0, ∀ N ≥ 3, ∀ κ, ∀ᶠ H in Polar.large P, ∀ F : Norm.Setup (whole P), F.z = L.z → F.H = H →
    ∀ {A : Norm.Atlas k F.toFibre}, L.IsAtlas A N κ y₀ → IsUniform A ∧ ∀ m (e : k = m + 2), M ∣ N → IsReady (F := F) (e ▸ A) N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' rank
  filter_upwards [eventually_isReady L, eventually_isUniform L] with y₀ ⟨M, ne, ready⟩ uniform
  refine ⟨M, ne, fun N three κ => ?_⟩
  filter_upwards [eventually_imp_distrib_left.2 (ready N three · κ), uniform] with H ready uniform F ez eH A atlas
  exact ⟨uniform F.toFibre isWhole ez eH atlas, fun j e dvd => by obtain rfl := Nat.add_right_cancel e; exact ready dvd F isWhole ez eH atlas⟩

end FormsAsCovers.Summit.Exact
