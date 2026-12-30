import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.Negligible
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.UpperBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Exponent

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open Grand.Variety (late)

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {φ₀ : Flow k₀} {φ : Flow k} {𝓣₀ : Smallness φ₀} {𝓣 : Smallness φ}
  {W₀ X M N V P : ℕ → Sys F} {W : ℕ → Sys Ω} {Λ L b u v ε η θ : ℝ} {r s : ℚ}

variable (σ 𝓣₀ 𝓣) in
structure IsCount (h : (ℕ → Sys F) → ℝ → ℝ) : Prop where
  reads {s : Set (ℕ → Sys F)} : s.Countable → ∃ (P : ℕ → Sys F) (κ : ℕ → ℝ), Systems k₀ late P ∧ 𝓣.Negligible late (famMap σ P) ∧ (∀ n, 0 < κ n) ∧
    ∀ N ∈ s, Systems k₀ late N → ∀ Λ ≥ 0, Tendsto (fun n => (P n * N n).hull k₀ (Λ * κ n) / κ n) late (𝓝 (h N Λ))
  le {N M : ℕ → Sys F} {Λ Λ' : ℝ} : 𝓣₀.LeUpToNegligible late N M → Systems k₀ late N → Systems k₀ late M → 0 ≤ Λ → Λ ≤ Λ' → h N Λ ≤ h M Λ'

theorem Smallness.Stable.isCount (𝓢 : 𝓣₀.Stable late W₀) (neg : ∀ {P}, 𝓣₀.Negligible late P → 𝓣.Negligible late (famMap σ P)) (x : Systems k₀ late X)
    (z : 𝓣.Negligible late (famMap σ X)) (u0 : 0 < u) : IsCount σ 𝓣₀ 𝓣 fun N Λ => 𝓢.hull (X * N) (Λ * u) / u where
  reads c := by
    obtain ⟨P, κ, -, small, p, h⟩ := 𝓢.bases (c.image (X * ·))
    exact ⟨P * X, (u * κ ·), small.systems.mul x, map_mul (famMap σ) P X ▸ (neg small).mul z, fun n => mul_pos u0 (p n), fun N m o Λ l =>
      (((h _ ⟨N, m, rfl⟩ (x.mul o)).tendsto_hull (mul_nonneg l u0.le)).div_const u).congr fun n => by simp only [Pi.mul_apply, mul_assoc, div_div, mul_comm (κ n)]⟩
  le := fun {N M Λ Λ'} ⟨P, small, under⟩ a b l le => div_le_div_of_nonneg_right (by
    have l' := mul_nonneg l u0.le
    obtain ⟨S, κ, base, -⟩ := 𝓢.exists_base₂ (x.mul b) x
    grw [𝓢.le_of_under (under.mul_left x) (by by_systems) (by by_systems) l', mul_left_comm, 𝓢.negligible_mul_le small (x.mul b) l', ← base.eq l',
      ← base.eq (mul_nonneg (l.trans le) u0.le)]
    exact hullIn_mono (base.negligible.systems.mul base.over) base.pos l' (by gcongr)) u0.le

variable [Complete F] [Complete Ω] (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (𝓢 : 𝓣.Stable late W)

variable (k₀ σ) in
structure Bounds (h : (ℕ → Sys F) → ℝ → ℝ) (ε : ℝ) (X : ℕ → Sys F) : Prop where
  whole {V : ℕ → Sys F} {Λ : ℝ} : Systems k₀ late V → 0 ≤ Λ → 𝓢.hull (famMap σ V) Λ ≤ h (X * V) Λ + 9 * ε * Λ
  sub {N V : ℕ → Sys F} {b L θ : ℝ} : Systems k₀ late V → IsPart k₀ late N V → Tendsto (fun n => (N n).rank / (V n).rank) late (𝓝 θ) → 0 ≤ b → 0 < L →
    𝓢.hull (famMap σ V) b ≤ θ * 𝓢.hull (famMap σ (X * N)) b + (8 * ε + h (X * V) L / L) * b + (1 + ε) * (h (X * V) L - θ * h (X * N) L)

include c

theorem IsCount.bounds {h} (count : IsCount σ 𝓣₀ 𝓣 h) (r₀ : k₀.Rich) (x : Systems k₀ late X) (m : Systems k₀ late M) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) (u0 : 0 < u)
    (v0 : 0 < v) (full : (1 - ε ^ 2) * u < h X u) (few : 𝓢.hull (famMap σ X) (2 / ε ^ 4 * u) < (1 + ε ^ 2) * u) (lo : (1 - ε ^ 2) * v < 𝓢.hull (famMap σ M) v)
    (hi : h (X * M) (2 * v) < h (X * M) v + ε ^ 4 * v) : Bounds k₀ σ 𝓢 h ε X := by
  have map {N} (x : Systems k₀ late N) : Systems k late (famMap σ N) := x.mono fun _ => over_emb c
  suffices ∀ {N V}, Systems k₀ late V → Systems k₀ late N → (∀ Λ ≥ 0, 𝓢.hull (famMap σ V) Λ ≤ h (X * V) Λ + 9 * ε * Λ) ∧ ∀ {b L θ}, IsPart k₀ late N V →
      Tendsto (fun n => (N n).rank / (V n).rank) late (𝓝 θ) → 0 ≤ b → 0 < L →
        𝓢.hull (famMap σ V) b ≤ θ * 𝓢.hull (famMap σ (X * N)) b + (8 * ε + h (X * V) L / L) * b + (1 + ε) * (h (X * V) L - θ * h (X * N) L) from
    ⟨fun y => (this y y).1 _, fun y s => (this y (s.systems y)).2 s⟩
  intro N V y z
  obtain ⟨P, κ, o, neg, p, a⟩ := count.reads (s := {X, X * M, X * V, X * N}) (by simp)
  obtain ⟨S, μ, over', -, q, base⟩ := 𝓢.bases ((show ({P * X, M, V, P * (X * N)} : Set _).Countable by simp).image (famMap σ))
  replace base N mem x Λ (l : 0 ≤ Λ) := (base _ ⟨N, mem, rfl⟩ (map x)).tendsto_hull l
  have drop {N Λ} (x : Systems k₀ late N) (l : 0 ≤ Λ) : 𝓢.hull (famMap σ (P * N)) Λ ≤ 𝓢.hull (famMap σ N) Λ := by rw [map_mul]; exact 𝓢.negligible_mul_le neg (map x) l
  have un n (y : ℝ) : μ n / κ n * (y * κ n) = y * μ n := by have := p n; field_simp
  have all : ∀ᶠ n in late, Commands k₀ (fun N => (sysMap σ N * S n).hull k) ε (μ n / κ n) (P n * X n) := by
    filter_upwards [o, x, m, (a X (by simp) x u u0.le).eventually_const_le full, (base M (by simp) m v v0.le).eventually_const_le lo,
      (base (P * X) (by simp) (o.mul x) _ (by positivity)).eventually_le_const ((drop x (by positivity)).trans_lt few),
      (a (X * M) (by simp) (x.mul m) (2 * v) (by positivity)).eventually_lt ((a (X * M) (by simp) (x.mul m) v v0.le).add_const _) hi] with n o x m full lo few hi
    simp only [mul_comm (S n), famMap_apply, Pi.mul_apply] at lo few
    refine (isReadingFunction_hull c r₀ 𝓢.rich (over' n).1).commands (o.mul x) m e0 e1 (div_pos (q n) (p n)) (mul_pos u0 (p n)) (mul_pos v0 (p n)) ?_ ?_ ?_ ?_
    · rwa [← mul_assoc, ← le_div_iff₀ (p n)]
    · rwa [un, ← mul_assoc, ← mul_assoc, ← div_le_iff₀ (q n)]
    · rw [un, ← mul_assoc]; exact fun b l => ((le_div_iff₀ (q n)).1 lo).trans (Sys.hull_mono (mul_pos v0 (q n)).le l)
    · rw [div_lt_iff₀ (p n), add_mul, div_mul_cancel₀ _ (p n).ne'] at hi; simpa only [Pi.mul_apply, mul_assoc] using hi.le
  refine ⟨fun Λ l => le_of_tendsto_of_tendsto (base V (by simp) y Λ l) ((a _ (by simp) (x.mul y) Λ l).add_const _) ?_, fun {b L θ} ⟨_, _, sub⟩ share b0 L0 => ?_⟩
  · filter_upwards [all, o, x, y] with n h o x y
    have := p n
    have le := h.hull_le c r₀ 𝓢.rich (over' n).1 (o.mul x) y e0.le (div_pos (q n) this).le (mul_nonneg l this.le)
    rw [un, mul_comm _ (S n)] at le
    exact (div_le_iff₀ (q n)).2 (le.trans_eq (by simp only [Pi.mul_apply, mul_assoc]; field_simp))
  have t := a _ (by simp) (x.mul y) L L0.le
  have := ge_of_tendsto' share fun n => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  grw [← drop (x.mul z) b0]
  refine le_of_tendsto_of_tendsto (base V (by simp) y b b0) (((share.mul (base _ (by simp) (o.mul (x.mul z)) b b0)).add (((t.div_const L).const_add _).mul_const b)).add
    ((t.sub (share.mul (a _ (by simp) (x.mul z) L L0.le))).const_mul _)) ?_
  filter_upwards [all, o, x, y, sub] with n h o x y sub
  have := p n
  have le := h.hull_le_sub c r₀ 𝓢.rich (over' n).1 (o.mul x) y e0.le (div_pos (q n) this).le sub.1 (mul_nonneg b0 (q n).le) (mul_pos L0 this)
  simp only [mul_comm _ (S n)] at le
  exact (div_le_iff₀ (q n)).2 (le.trans_eq (by have := q n; simp only [famMap, MonoidHom.compLeft_apply, Function.comp, Pi.mul_apply, mul_assoc]; field))

variable (w : 𝓣₀.IsRuler late W₀) (same : ∀ t > 0, famMap σ (φ₀.along t W₀) = φ.along t W) {α : Type*} {l : Filter α} {h : α → (ℕ → Sys F) → ℝ → ℝ}
  (count : ∀ᶠ a in l, IsCount σ 𝓣₀ 𝓣 (h a)) (vol : ∀ t > (0 : ℚ), ∀ Λ > 0, Tendsto (h · (φ₀.along t W₀) Λ) l (𝓝 (min ((t : ℝ) ^ 𝓢.D) Λ)))
include w same

omit [Complete F] [Complete Ω] in
theorem hull_map_ruler (s0 : 0 < s) (z : 0 ≤ Λ) : 𝓢.hull (famMap σ (φ₀.along s W₀)) Λ = min ((s : ℝ) ^ 𝓢.D) Λ := by
  have sD : 0 < (s : ℝ) ^ 𝓢.D := by positivity
  have o : Systems k late (famMap σ (φ₀.along 1 W₀)) := (w.systems.along (φ := φ₀) one_pos).mono fun _ => over_emb c
  rw [same 1 one_pos, φ.along_one] at o
  have := 𝓢.flow o (div_nonneg z sD.le) s0
  rwa [𝓢.ruler (by positivity), mul_min_of_nonneg _ _ sD.le, mul_div_cancel₀ _ sD.ne', mul_one, ← same s s0] at this

include count vol

theorem eventually_bounds (s0 : 0 < s) (e0 : 0 < ε) (e1 : ε ≤ 1 / 4) : ∀ᶠ a in l, Bounds k₀ σ 𝓢 (h a) ε (φ₀.along s W₀) := by
  obtain ⟨t, t0, near⟩ : ∃ t > (0 : ℚ), ((s + t : ℚ) : ℝ) ^ 𝓢.D < (1 + ε ^ 4) * (t : ℝ) ^ 𝓢.D := by
    obtain ⟨x, x0 : 0 < x, l⟩ := (eventually_mem_nhdsWithin.and ((tendsto_add_rpow one_pos 𝓢.D).eventually_lt_const (u := 1 + ε ^ 4) (by simp; positivity))).exists
    refine ⟨s / x, by positivity, ?_⟩
    rw [show s + s / x = (x + 1) * (s / x) by field_simp, Rat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; gcongr
  have sD : 0 < (s : ℝ) ^ 𝓢.D := by positivity
  have tD : 0 < (t : ℝ) ^ 𝓢.D := by positivity
  have less {y : ℝ} (z : 0 < y) : (1 - ε ^ 2) * y < min y y := by rw [min_self]; exact mul_lt_of_lt_one_left z (sub_lt_self _ (by positivity))
  filter_upwards [count, (vol s s0 _ sD).eventually_const_lt (less sD), (vol _ (add_pos s0 t0) _ (mul_pos two_pos tD)).eventually_lt
    ((vol t t0 _ tD).add_const (ε ^ 4 * (t : ℝ) ^ 𝓢.D)) (min_lt_of_left_lt (by rw [min_self]; linarith))] with a count full hi
  refine count.bounds (M := φ₀.along t W₀) c 𝓢 w.rich (by by_systems) (by by_systems) e0 e1 sD tD full ?_ ?_ ?_
  · rw [hull_map_ruler c 𝓢 w same s0 (by positivity)]; exact min_lt_of_left_lt (lt_mul_of_one_lt_left sD (by simp; positivity))
  · rw [hull_map_ruler c 𝓢 w same t0 tD.le]; exact less tD
  · linarith [count.le (w.add s0 t0) (by by_systems) (by by_systems) (mul_pos two_pos tD).le le_rfl,
      count.le (.of_under (.mul_self w.rich (w.systems.along (φ := φ₀) t0) (w.systems.along (φ := φ₀) s0))) (by by_systems) (by by_systems) tD.le le_rfl]

theorem eventually_hull_map_le (s0 : 0 < s) (y : Systems k₀ late V) (z : 0 ≤ Λ) (η0 : 0 < η) : ∀ᶠ a in l, 𝓢.hull (famMap σ V) Λ ≤ h a (φ₀.along s W₀ * V) Λ + η := by
  obtain ⟨ε, e0, lt⟩ := exists_pos_mul_lt η0 (9 * Λ)
  exact (eventually_bounds (ε := min ε (1 / 4)) c 𝓢 w same count vol s0 (by positivity) (min_le_right ..)).mono fun a b => by grw [b.whole y z, min_le_left]; linarith

theorem eventually_abs_le (bounded : 𝓣.Bounded late W) (neg : 𝓣₀.Negligible late P) (r0 : 0 < r) (part : IsPart k₀ late N (P * φ₀.along r W₀)) (big : (r : ℝ) ^ 𝓢.D ≤ Λ) (η0 : 0 < η) :
    ∀ᶠ s in 𝓝[>] 0, ∀ᶠ a in l, |h a (φ₀.along s W₀ * N) Λ - 𝓢.hull (famMap σ N) Λ| ≤ η := by
  have map {N} (x : Systems k₀ late N) : Systems k late (famMap σ N) := x.mono fun _ => over_emb c
  have y : Systems k₀ late (P * φ₀.along r W₀) := by by_systems
  have x := part.systems y
  have rD : 0 < (r : ℝ) ^ 𝓢.D := by positivity
  have z := rD.trans_le big
  obtain ⟨θ, θ0, share⟩ : ∃ θ > 0, Tendsto (fun n => (N n).rank / ((P * φ₀.along r W₀) n).rank) late (𝓝 θ) := by
    obtain ⟨γ, γ0, sub⟩ := part
    have mem := (sub.and y).mono fun n h => And.intro ((le_div_iff₀ h.2.pos).2 h.1.2) ((div_le_one h.2.pos).2 h.1.1.rank_le)
    have t := tendsto_limUnder_of_mem mem
    exact ⟨_, γ0.trans_le (ge_of_tendsto t (mem.mono fun _ h => h.1)), t⟩
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), θ * ε + (8 * ε + ((r : ℝ) ^ 𝓢.D + ε) * ε) * Λ + ε + ε * ((r : ℝ) ^ 𝓢.D + ε) < θ * η :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using mul_pos θ0 η0)
  obtain ⟨ε, lt, e0, e1⟩ := (Eventually.and (nhdsWithin_le_nhds this) (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp))).exists
  obtain ⟨δ, d, small⟩ := 𝓢.small (map x) z.le e0
  filter_upwards [self_mem_nhdsWithin, bounded δ d, (tendsto_add_rpow r0 𝓢.D).eventually_lt_const (lt_add_of_pos_right _ e0)] with s (s0 : 0 < s) tiny near
  have L0 : 0 < max Λ ε⁻¹ := by positivity
  filter_upwards [count, eventually_bounds c 𝓢 w same count vol s0 e0 e1, eventually_hull_map_le c 𝓢 w same count vol s0 x z.le η0,
    (vol _ (add_pos s0 r0) _ L0).eventually_le_const (min_lt_of_left_lt near)] with a count b low top
  refine abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left ?_ θ0, by linarith⟩
  replace top := (count.le (N := φ₀.along s W₀ * (P * φ₀.along r W₀)) (.trans ⟨P, neg, .of_eq (mul_left_comm ..)⟩ (w.add s0 r0)) (by by_systems) (by by_systems) L0.le le_rfl).trans top
  have whole := 𝓢.le_of_under (.mul_self 𝓢.rich (map (w.systems.along (φ := φ₀) r0)) (map neg.systems)) (map (by by_systems)) ((map neg.systems).mul (map (by by_systems))) z.le
  rw [hull_map_ruler c 𝓢 w same r0 z.le, min_eq_left big, ← map_mul] at whole
  replace small := small _ tiny
  rw [← same s s0, ← map_mul] at small
  have o := (w.systems.along (φ := φ₀) s0).mul x
  have mono := count.le (.refl _) o o z.le (le_max_left Λ ε⁻¹)
  have pos : 0 ≤ h a (φ₀.along s W₀ * N) (max Λ ε⁻¹) := by
    obtain ⟨_, κ, -, -, p, t⟩ := count.reads (Set.countable_singleton (φ₀.along s W₀ * N))
    exact ge_of_tendsto' (t _ rfl o _ L0.le) fun n => div_nonneg (Sys.hull_nonneg (mul_pos L0 (p n)).le) (p n).le
  have tail := (div_le_div₀ (by positivity) top (inv_pos.2 e0) (le_max_right Λ ε⁻¹)).trans_eq (div_inv_eq_mul ..)
  linear_combination whole + b.sub y part share z.le L0 + θ * small + θ * mono + ε * θ * pos + (1 + ε) * top + Λ * tail + lt

end FormsAsCovers.Powers
