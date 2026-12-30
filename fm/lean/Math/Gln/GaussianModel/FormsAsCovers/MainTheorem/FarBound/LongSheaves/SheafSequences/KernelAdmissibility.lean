import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.FactorExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LargeField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Seeded
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds
open Grand.Variety hiding Term
open Diagonal.True (Footed Fibred Amalgam)
open Diagonal.True.Fibred (Within slight square)
open FormsAsCovers.Cover.Model (Special)
open Exact (IsBasePolytope IsOwn)
open scoped Pointwise

variable {G : Main.Given} {C : Main.Choices G} {P P₀ α ι : Type} [Divisors P] [Divisors P₀] [Nonempty P₀] [Fintype α] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} [NeZero d] [NeZero d₀]
  {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {turn : (α → FormsAsCovers.Cover.Model.Special G.n) → P → P} {c : P → Grand.Chain (Graph.base G.n)} (R : Seeded C.o ι C.𝓖 X X₀ turn c)

theorem shares : Second.Shares R.map.base R.pairing := fun D m U large => by
  obtain ⟨t, (t0 : 0 < t), le⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  obtain ⟨g, i, u, spans⟩ := R.flow_over_base.isBase.spans D m _ (inv_pos.2 t0)
  replace le := (inv_smul_le_iff_of_pos t0).2 le
  refine ⟨g, sections_mono₂ le i, u, (spans.weaken le).mono fun _ => .imp (R.map.base.le D ·) fun m => ?_⟩
  obtain ⟨z, rfl⟩ := mk₂_surjective.exists.1 m
  change twice (square R.amalgam).x _ = twice (square R.amalgam).y _
  simp only [twice_mk, (square R.amalgam).agree]

variable {R} in
theorem Thin.isSound {V} (T : R.Thin V) {t} (f : Subquotient₃.ScaledKernel T.kernel t) (t0 : 0 < t) {H : (convex P).Convex} (large : IsLarge H.1)
    (low : H.1 ∘ R.along.lines.zero ∘ R.along.fst ≤ H) : Second.IsSound (d₀ + d + 2) f H := by
  have old : IsLarge (H.1 ∘ R.along.lines.zero) := large.imp fun _ => .imp_right fun l p => le_of_eq_of_le (by simp [R.along.major, R.along.fst_pair, R.along.υ_pair]) (l (R.along.pair p 0))
  refine Second.isSound (c := ∑ e, |R.along.lines.slope H.1 e|) f t0 R.shares R.along.toLined (R.along.convex H.2) old large (by positivity)
    ⟨low, (R.along.lines.le_prod H.2).trans (add_le_add le_rfl ?_)⟩ (R.along.countable_not_full (R.along.agree R.seed₀ _) R.lowering (R.seed.contactTransfer _ T.same) T.kernel.free old 0) R.isRegular
  rw [Finset.sum_smul]
  exact Finset.sum_le_sum fun e _ p => mul_le_mul (le_abs_self _) (le_trans (by obtain ⟨_, _ | _⟩ := e <;> simp [Line.pole, le_abs_self, neg_le_abs])
    (Finset.single_le_sum (f := (|R.along.υ · p|)) (fun _ _ => abs_nonneg _) (Finset.mem_univ e.1))) le_sup_right (abs_nonneg _)

end FormsAsCovers.Summit.Far.Seeded
