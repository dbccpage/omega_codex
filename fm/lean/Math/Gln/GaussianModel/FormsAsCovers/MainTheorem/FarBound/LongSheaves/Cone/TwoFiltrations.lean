import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.BaseSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.FiltrationHypotheses

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply.FirstCornerCoverData
open Filter _root_.FormsAsCovers.Summit.Main Diagonal.LatticeTranslates
open Second (native)
open Grand.Limit (Divisors IsConvex)
open scoped NNReal

theorem linear_sup (a b : ℕ) : ∃ e, ∀ n, a ⊔ b * n ≤ e * (n + 1) := ⟨a + b, fun n => sup_le (by nlinarith) (by nlinarith)⟩

variable {G : Given} {C : Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ c₁ c₃ depth : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → Cover.Model.Special G.n) → P → P} {w : Fibres.FactorWithLines C.pr C.total X} {mid : P → P} {s : ℚ} {ρ pick φ guides}
  (x : Far.Steady.FlatGeometry (w := w) (s := s) ι X₀ turn mid ρ φ guides) (W : Global.Walls x.R.along.toProduct (ρ.lineTestList pick)) (U : Line.Widths ι d₀ d) {H₀ : (convex P₀).Convex} {H : (convex P).Convex}
  (L : Line.Levels x.R.along.lines H₀ H) {Z tips : P → ℝ} {δ t a ε : ℝ} {p : LevelParameters₂ x.foot (x.S.link ⊤) (torus x.S) x.R.map.base H Z tips c₁ c₃ δ (x.foot.K ⊔ W.depth ·)}
  {I : Type} {𝓵 : Filter I} {N : I → Diagonal.Native X} {u : FirstCornerCoverData p 𝓵 N} {cell} {T : x.R.Thin cell} {f : Subquotient₃.ScaledKernel T.kernel t} {M : ∀ i, (N i).Limit} [∀ i, Boxes.Faithful (M i)] {Φ Ψ}
  (k : u.Ladders f M a Φ Ψ) (M' : ∀ i, (native f (M i).host).Limit) [∀ i, Boxes.Faithful (M' i)] [∀ i, Second.LosProperty (M' i)] {L₀ : I → Line.Levels x.R.along.lines H₀ H} {wall width : I → ℕ}

include k in
set_option maxHeartbeats 400000 in
theorem Ladders.isSupplied (two : 2 ≤ d) (bundles : HasBundles (x.S.link ⊤) H Z f p.a p.b) (pos : 0 < ε) (scale : ∃ c : ℕ, ∀ i, wall i ≤ u.S i ∧ u.S i ≤ c * wall i ∧ width i ≤ c * u.S i)
    (twist : ∀ᶠ i in 𝓵, (4 * U.N * width i) • ρ.b.z + (4 * U.N * width i) • (x.T.core x.S.blank.ord depth)⁻ ≤ (u.W i).1)
    (low : ∀ᶠ i in 𝓵, ∀ k ∈ (L₀ i).kill, ∃ (g : Deg H) (ψ : x.S.blank.Ω), (X.self.all.cox H).form g = k ∧ 0 ≤ g.1 ∧ x.S.blank.ord ψ ∘ x.R.along.lines.zero ≤ g.1 ∘ x.R.along.lines.zero ∧
      u.MapsBaseIntoRelations i ψ.1) {K} (le : ∀ i, u.dead f M a Φ Ψ M' ε i ≤ K i) : End.IsSupplied x W U L 𝓵 M' (fun i => u.rung f M a i (Φ i 0)) (Ψ · 0) K L₀ depth wall width := by
  intro _ cell T' t' t0 β _ _ list deg
  refine (k.exists_goods two M' (ℓ := x.R.along.toLined) (δ₀ := x.R.lowering) (f' := T'.flowed t0) (n := U.N) (g := L.fits.mid L.h) (list := list) bundles (linear_sup _ (64 * W.e))
    (x.S.isWide t0 T') (Rat.cast_pos.2 t0) pos scale (W.tendsto_depth.eventually_ge_atTop depth) ((W.tendsto_depth.eventually_ge_atTop _).mono fun _ => sup_eq_right.2) deg).imp
      fun size h σ O eq fits => ?_
  exact (h σ eq fits.nonneg).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    twist.mono fun i le ψ l => h.2.2.2.2.2.1 i ψ _ (x.S.blank_orders ψ).2 (l.trans le),
    low.mono fun i k z mem => (k z mem).imp fun _ => .imp fun ψ k => ⟨k.1, k.2.1, k.2.2.1, h.2.2.2.2.2.2.1 i ψ _ (x.S.blank_orders ψ).2 k.2.2.2⟩, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.imp fun _ => .imp_right (·.mono fun i k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.trans (le i)⟩)⟩

end FormsAsCovers.Summit.Far.Supply.FirstCornerCoverData
