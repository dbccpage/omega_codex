import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SecondHullLinearGaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.PolarisedConstruction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MonomialFiltrations.SolutionLifting

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Supply
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Diagonal
open Second (native cover)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open Wild.Base (surface)
open Wide (acting IsLadder)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P Q E : Type} [Graph.Meets 1 P] [Divisors Q] [AddCommGroup E] [Module ℚ E] {Ω : Submodule ℚ E} {r : ℕ} [NeZero r] {X : Summit.Model Q r} {X₀ : Summit.Model P 2}
  {T : Steady.Strip Ω} {τ : Torus E X₀} (F : Steady.Foot T τ) {Y : X₀.Over} (π : Boxes.Link (surface Y ⊤) X) (μ : Torus E X) (𝓑 : Diagonal.Base X) (H Z tips : Q → ℝ) (c₁ c₃ : ℕ) (δ : ℝ) (j : ℕ → ℕ)

theorem large_mono {A B : Q → ℝ} : IsLarge A → A ≤ B → IsLarge B | ⟨c, p, l⟩, k => ⟨c, p, l.trans (smul_le_smul_of_nonneg_left k p.le)⟩

abbrev aspect (n : ℕ) : ℕ := 2 * j n + (n + 1)

structure LevelParameters₂ where
  ν : P → ℝ
  (C₀ c₂ C : ℕ)
  (T₀ least : ℕ → ℕ)
  a : ℕ → Q → ℝ
  b : Q → ℝ
  ground : Ground F π μ H Z tips 𝓑 ν C₀
  big : ∀ D ∈ 𝓑.cone, ∃ n : ℕ, D ≤ n • Z
  narrow : δ ∈ Set.Ioc 0 1
  deep (n : ℕ) : F.K ≤ j n
  start : IsConvex b ∧ H ≤ b ∧ ∀ S > 0, IsConvex (a S) ∧ (c₁ + 2) • (H + (S * C₀) • tips) ≤ a S ∧ a S + b ≤ c₂ • (H + S • Z)
  late (n : ℕ) : r + 16 * Cone.steps n ^ 6 + (n + 1) ^ 2 ≤ least n
  rung (n S : ℕ) : least n ≤ S → MonomialFiltrationStep π ((F.crosses Y).cross (aspect j n)).A (F.R (j n)) (stride r C S) (C * S)
  scalars (n S l) : (rung n S l).scalars ⊆ Double.monomial μ '' Ω ∩ centralSections X ((T₀ n * S) • π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻))
  stocks (n S l) ⦃wide β F₀ t⦄ ⦃κ : Diagonal.Kernel 𝓑 wide β F₀⦄ (f : Subquotient₃.ScaledKernel κ t) : KernelExchangeHypotheses f → ∀ ⦃h N⦄ (u : Input μ H Z tips T t C₀ c₁ c₂ c₃ S δ h N) (M : N.Limit) [Boxes.Faithful M],
    (∀ φ ∈ Ω, Double.Agrees M f (Double.monomial μ φ)) → ∀ G : Deg h, IsConvex G.1 → (T₀ n * S) • π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻) ≤ G.1 →
      Stocks τ f u ν M (rung n S l) (n + 1) (rungs r C (n + 1) (aspect j n)) (T₀ n) G

variable {F π μ 𝓑 H Z tips c₁ δ j}

theorem Ground.exists_level_filtration_data {ν C₀ b} {c₂ : ℕ} {a : ℕ → Q → ℝ} (k : Ground F π μ H Z tips 𝓑 ν C₀) (big : ∀ D ∈ 𝓑.cone, ∃ n : ℕ, D ≤ n • Z) (narrow : δ ∈ Set.Ioc 0 1) (deep : ∀ n, F.K ≤ j n)
    (start : IsConvex b ∧ H ≤ b ∧ ∀ S > 0, IsConvex (a S) ∧ (c₁ + 2) • (H + (S * C₀) • tips) ≤ a S ∧ a S + b ≤ c₂ • (H + S • Z)) :
    ∃ p : LevelParameters₂ F π μ 𝓑 H Z tips c₁ c₃ δ j, p.a = a ∧ p.b = b := by
  obtain ⟨C, each⟩ := k.exists_stocks c₁ c₂ c₃ narrow
  choose T₀ each using fun n => each (Λ := aspect j n) (deep n) (by simp) n.succ_pos (rungs r C (n + 1) (aspect j n))
  choose least each using fun n => eventually_atTop.1 ((eventually_ge_atTop (r + 16 * Cone.steps n ^ 6 + (n + 1) ^ 2)).and (each n))
  choose late rung scalars stocks using each
  exact ⟨⟨ν, C₀, c₂, C, T₀, least, a, b, k, big, narrow, deep, start, (late · _ le_rfl), rung, scalars, stocks⟩, rfl, rfl⟩

variable {c₃} (p : LevelParameters₂ F π μ 𝓑 H Z tips c₁ c₃ δ j) {wide β F₀} {κ : Diagonal.Kernel 𝓑 wide β F₀} {t : ℝ} (f : Subquotient₃.ScaledKernel κ t)

abbrev LevelParameters₂.length (n : ℕ) : ℕ := letI m := rungs r p.C (n + 1) (aspect j n); (n + 1) ^ 2 * (m + m)

variable (π H Z) in
def HasBundles (a : ℕ → Q → ℝ) (b₁ : Q → ℝ) : Prop := ∀ ⦃D⦄, IsConvex D → ∃ D₁ ≥ D, IsConvex D₁ ∧ ∀ ⦃J : Type⦄ [Fintype J] (lv : J → ℝ≥0), ∃ (𝓔 : _) (U b : Q → ℝ) (u : J → ℝ≥0),
  (H ≤ U ∧ IsConvex U ∧ IsConvex b ∧ IsLarge b) ∧ ∀ S > (0 : ℕ), ∀ (k) ⦃N : Native X⦄ ⦃Γ ρ⦄ (M : N.Limit) [Boxes.Faithful M] (L : (native f M.host).Limit) [Boxes.Faithful L], Boxes.IsFree N Γ ρ →
    ∃ B : Boxes.Rows (surface Y ⊤) r 𝓔 (Boxes.space ⟨L.R⟩ (L.w.comp π.j)), S ^ 2 * B.u ≤ u k * (ρ * X.vol (H + S • Z)) ∧
      ∀ D, B.row D = L.hull (cover f M.host D₁ (M.hull (Γ (a S)) b₁)) (b + (lv k : ℝ) • U + π.pull D)

structure FirstCornerCoverData {I : Type} (l : Filter I) (N : I → Native X) where
  (n S : I → ℕ)
  grows : Tendsto (fun i => (n i, S i)) l (atTop.curry atTop)
  h : I → (convex Q).Convex
  Γ (i : I) : (Q → ℝ) → (N i).Sub
  ρ : I → ℝ
  rel (i : I) : Deg (h i) → (N i).Sub
  (o x x₁ W G : ∀ i, Deg (h i))
  θ : ℝ
  narrow : θ ∈ Set.Ioc 0 1
  late (i : I) : p.least (n i) ≤ S i
  polar (i : I) : (h i).1 = H + S i • Z
  free (i : I) : Boxes.IsFree (N i) (Γ i) (ρ i)
  size : ∃ m, ∀ i, ρ i * X.vol (h i) ≤ m
  lattice (i : I) : (N i).Lattice (rel i) ∧ ∀ D, rel i D ≤ Γ i ↑(D + o i)
  kills (i : I) : ∃ g : Deg (h i), g.1 ≤ (c₃ * S i) • (μ.ord T.y)⁺ ∧ ∀ D, Γ i ↑(D - g + o i) ≤ rel i D
  foot (i : I) : IsConvex (x i + o i).1 ∧ H ≤ (x i + o i).1 ∧ (x i + o i).1 + θ • (h i).1 ≤ c₁ • (h i).1
  old (i : I) : IsConvex (x₁ i + o i).1 ∧ (x i + W i).1 ≤ (x₁ i).1
  low : (∀ i, (W i).1 ∈ 𝓑.cone) ∧ ∃ c : ℕ, ∀ i, (W i).1 ≤ (c * S i) • π.pull ((F.crosses Y).cross 1).A
  long (i : I) : IsConvex (G i).1 ∧ (p.T₀ (n i) * S i) • π.pull ((-τ.ord T.ξ)⁺ + (T.core τ.ord 0)⁻) ≤ (G i).1
  bounded (k : ℕ) : ∃ c : ℝ, ∀ i, n i = k → (x₁ i + G i + G i + o i).1 ≤ c • (h i).1

namespace FirstCornerCoverData
variable {p} {I : Type} {l : Filter I} {N : I → Native X} (u : FirstCornerCoverData p l N) (M : ∀ i, (N i).Limit) (α : ℝ) (i : I)

abbrev rung (V : (N i).Sub) : (native f (M i).host).Sub := cover f (M i).host (t • α • H) ((M i).hull V (u.θ • (u.h i).1))

abbrev last : Deg (u.h i) := letI q := (convex Q).polar (u.h i); u.θ • q + (u.x₁ i + (u.G i + δ • q)) + δ • q + (u.G i + δ • q)

abbrev scalars := (p.rung (u.n i) (u.S i) (u.late i)).scalars

theorem scale : r ≤ u.S i ∧ 16 * Cone.steps (u.n i) ^ 6 ≤ u.S i ∧ (u.n i + 1) ^ 2 ≤ u.S i ∧ 0 < u.S i := by have := (p.late (u.n i)).trans (u.late i); have := NeZero.pos r; omega

theorem level : Tendsto (u.n · + 1) l atTop := (tendsto_add_atTop_nat 1).comp (tendsto_fst.comp (u.grows.mono_right curry_le_prod))

abbrev fibre (k : ℕ) : Filter I := comap u.S atTop ⊓ 𝓟 {i | u.n i = k}

theorem eventually {q : I → Prop} (h : ∀ k, ∀ᶠ i in u.fibre k, q i) : ∀ᶠ i in l, q i :=
  (u.grows.eventually (p := fun x => ∀ i, u.S i = x.2 → u.n i = x.1 → q i) (eventually_curry_iff.2 (.of_forall fun k => eventually_comap.1 (eventually_inf_principal.1 (h k))))).mono fun i k => k i rfl rfl

theorem long_nonneg : 0 ≤ (u.G i).1 := (nsmul_nonneg ((map_zero π.pull).ge.trans (π.mono (add_nonneg (posPart_nonneg _) (negPart_nonneg _)))) _).trans (u.long i).2

theorem nonneg : 0 ≤ (u.h i).1 := (add_nonneg p.ground.slow.2.nonneg (nsmul_nonneg (p.ground.nonneg p.ground.mem.1) _)).trans (u.polar i).ge

variable [∀ i, Boxes.Faithful (M i)] {f} (exchange_hypotheses : KernelExchangeHypotheses f)
include exchange_hypotheses

theorem roots {l : Filter I} (lim : Tendsto u.S l atTop) {V : ∀ i, (N i).Sub} {c : ℝ} (le : ∀ᶠ i in l, ∃ a ≤ c • (u.h i).1, V i ≤ u.Γ i a) :
    Wide.Roots (l := l) (V := V) M f H fun i => u.S i • Z := by
  have Z0 := p.ground.nonneg p.ground.mem.1
  refine ⟨exchange_hypotheses, p.ground.slow.1, p.ground.slow.2, fun _ => nsmul_mem p.ground.mem.1 _, fun D mem x x0 => ?_, fun C => ?_⟩
  · obtain ⟨a, le⟩ := p.big D mem
    filter_upwards [((tendsto_natCast_atTop_atTop.comp lim).const_mul_atTop x0).eventually_ge_atTop a] with i k
    grw [le, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; exact smul_le_smul_of_nonneg_right k Z0
  obtain ⟨m, size⟩ := u.size
  refine ⟨((|c| + 1 + |C|) ^ r * m).toNNReal, le.mono fun i le => ?_⟩
  rw [← u.polar]; obtain ⟨a, low, sub⟩ := le; have up := u.nonneg i; have cv : IsConvex (u.h i).1 := (u.h _).2
  refine (Gauge.mono_left _ (((M _).hull_mono (sub.trans ((u.free _).mono (low.trans (smul_le_smul_of_nonneg_right (a₂ := |c| + 1) (by linarith [le_abs_self c]) up))))).trans
    (LatticeTranslates.spanned_mono (smul_le_smul_of_nonneg_right (le_abs_self C) up)))).trans (((u.free _).size_hull (M _) (isConvex_smul cv _)
      (Second.large_smul (by positivity) (large_mono p.ground.slow.2 ((le_add_of_nonneg_right (nsmul_nonneg Z0 _)).trans (u.polar _).ge))) (isConvex_smul cv _)).trans_le (ENNReal.ofReal_le_ofReal ?_))
  grw [← add_smul, X.vol_smul cv (by positivity), mul_left_comm, size]

variable {α} (α0 : 0 < α) {D₁ : Q → ℝ} (high : t • α • H + (2 + 2 * t) • H ≤ D₁ ∧ IsConvex D₁)

abbrev input : Input μ H Z tips T t p.C₀ c₁ p.c₂ c₃ (u.S i) δ (u.h i) (N i) :=
  have t0 := exchange_hypotheses.pos; have δ0 := p.narrow.1; have cv := p.ground.slow.1; have H0 := p.ground.slow.2.nonneg; have start := p.start.2.2 _ (u.scale i).2.2.2
  have less : (δ / (u.n i + 1)) • H ≤ δ • H := smul_le_smul_of_nonneg_right (div_le_self δ0.le (by simp)) H0
  have least := less.trans (smul_le_of_le_one_left H0 p.narrow.2)
  { Γ := u.Γ i, rel := u.rel i, o := u.o i, x := u.x i, x₁ := u.x₁ i, b := u.θ • (convex Q).polar _, a := p.a (u.S i), b₁ := p.b, w := (δ / (u.n i + 1)) • H, D₀ := t • α • H, D₁
    polar := u.polar i, free := ⟨_, u.free i⟩, lattice := u.lattice i, kills := u.kills i, early := (u.foot i).2.2, bundle := u.polar i ▸ start.2
    convex := ⟨isConvex_smul cv _, isConvex_smul (isConvex_smul cv α) t, (u.foot i).1, (u.old i).1, high.2, start.1, p.start.1⟩
    room := ⟨_, u.narrow.1, (sub_self (u.θ • (u.h i).1)).symm ▸ .zero⟩
    nonneg := ⟨H0.trans (u.foot i).2.1, smul_nonneg u.narrow.1.le (u.nonneg i), (le_add_of_nonneg_right (p.ground.nonneg (u.low.1 i))).trans (u.old i).2⟩
    margin := ⟨Second.large_smul (by positivity) p.ground.slow.2, less, least.trans p.start.2.1, (add_le_add le_rfl (smul_le_smul_of_nonneg_left least (by positivity))).trans high.1⟩ }

end FirstCornerCoverData
end FormsAsCovers.Summit.Far.Supply
