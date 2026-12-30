import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Sharp

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {M N S W Y Z : I → Sys Ω} {κ κ' : I → ℝ}
  {Λ θ ε σ c : ℝ} {r s t : ℚ}

namespace Smallness

local notation "D" => dim 𝓣 𝒰 W

variable (𝓣 𝒰 W) in
structure Good (S : I → Sys Ω) (κ : I → ℝ) : Prop where
  negligible : 𝓣.Negligible 𝒰 S
  pos (n) : 0 < κ n
  lo {t : ℚ} : 0 < t → (t : ℝ) ^ 𝓣.dim 𝒰 W ≤ hullIn k 𝒰 (S * φ.along t W) κ ((t : ℝ) ^ 𝓣.dim 𝒰 W)
  hi {s t : ℚ} : 0 < s → 0 < t → HasFewFunctionsInMean k 𝒰 (S * (φ.along s W * φ.along t W)) κ (((s + t : ℚ) : ℝ) ^ 𝓣.dim 𝒰 W)

variable (𝓣 𝒰 W) in
def stableHull (N : I → Sys Ω) (Λ : ℝ) : ℝ := sInf {x | ∃ S κ s, 𝓣.Good 𝒰 W S κ ∧ 0 < s ∧ hullIn k 𝒰 (S * φ.along s W * N) κ Λ = x}

namespace Good
variable (g : 𝓣.Good 𝒰 W S κ) (w : 𝓣.IsRuler 𝒰 W)
include g w

theorem hull_le (s0 : 0 < s) (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : 𝓣.stableHull 𝒰 W N Λ ≤ hullIn k 𝒰 (S * φ.along s W * N) κ Λ := by
  refine csInf_le ⟨0, ?_⟩ ⟨S, κ, s, g, s0, rfl⟩
  rintro _ ⟨S, κ, s, ⟨_, p, -⟩, _, rfl⟩
  exact hullIn_nonneg (by by_systems) p l

theorem along (r0 : 0 < r) : 𝓣.Good 𝒰 W (φ.along r⁻¹ S) fun n => (r : ℝ) ^ D * κ n := by
  have := g.negligible
  have i := inv_pos.2 r0
  have rD : 0 < (r : ℝ) ^ D := by positivity
  have mul {t : ℚ} (t0 : 0 < t) : (r : ℝ) ^ D * (t : ℝ) ^ D = ((r * t : ℚ) : ℝ) ^ D := by rw [Rat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  refine ⟨this.along i, fun n => mul_pos rD (g.pos n), fun t0 => ?_, fun s0 t0 => ?_⟩
  · rw [φ.hullIn_along_mul i, inv_inv, φ.along_along r0 t0, hullIn_unit (by by_systems) g.pos rD (by positivity), le_div_iff₀' rD, mul t0]
    exact g.lo (mul_pos r0 t0)
  · rw [negligible_unit_of_finite_mean rD g.pos, mul (add_pos s0 t0), mul_add, HasFewFunctionsInMean, φ.hullIn_along_mul i, inv_inv, map_mul, φ.along_along r0 s0, φ.along_along r0 t0]
    exact g.hi (mul_pos r0 s0) (mul_pos r0 t0)

variable [Complete Ω]

theorem controls (s0 : 0 < s) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (m : Systems k 𝒰 M) (p : ∀ n, 0 < κ' n)
    (lo : ∀ t > (0 : ℚ), (t : ℝ) ^ D ≤ hullIn k 𝒰 (M * φ.along t W) κ' ((t : ℝ) ^ D))
    (few : hullIn k 𝒰 (M * (S * φ.along s W)) κ' (2 / ε ^ 4 * (s : ℝ) ^ D) < (1 + ε ^ 2) * (s : ℝ) ^ D) :
    ∀ᶠ n in 𝒰, Controls k ε (κ' n / κ n) ((S * φ.along s W) n) (M n) := by
  have := g.negligible
  obtain ⟨t, t0, near⟩ : ∃ t > (0 : ℚ), ((s + t : ℚ) : ℝ) ^ D < (1 + ε ^ 4) * (t : ℝ) ^ D := by
    obtain ⟨x, x0 : 0 < x, l⟩ := (eventually_mem_nhdsWithin.and ((tendsto_add_rpow one_pos D).eventually_lt_const (u := 1 + ε ^ 4) (by simp; positivity))).exists
    refine ⟨s / x, by positivity, ?_⟩
    rw [show s + s / x = (x + 1) * (s / x) by field_simp, Rat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]; gcongr
  have sD : 0 < (s : ℝ) ^ D := by positivity
  have tD : 0 < (t : ℝ) ^ D := by positivity
  have less {y : ℝ} (z : 0 < y) : (1 - ε ^ 2) * y < y := mul_lt_of_lt_one_left z (sub_lt_self _ (by positivity))
  have o : Systems k 𝒰 (S * φ.along s W) := by by_systems
  have big := w.systems.along (φ := φ) t0
  filter_upwards [o, m, big, eventually_le_hull o g.pos sD.le ((less sD).trans_le (g.lo s0)), eventually_hull_le (m.mul o) p (by positivity) few,
    eventually_le_hull (m.mul big) p tD.le ((less tD).trans_le (lo t t0)), (tendsto_hullIn (Λ := 2 * (t : ℝ) ^ D) (o.mul big) g.pos (by positivity)).eventually_lt
      ((tendsto_hullIn (o.mul big) g.pos tD.le).add_const (ε ^ 4 * (t : ℝ) ^ D)) (by
        have a := (g.lo t0).trans (hullIn_le_mul (Y := φ.along s W) (by by_systems) g.pos w.rich (by by_systems) tD.le)
        have b := g.hi s0 t0 (2 * (t : ℝ) ^ D) (by positivity)
        rw [mul_right_comm] at a
        rw [← mul_assoc] at b
        linarith)] with n o m big full few lo hi
  have := p n
  have := g.pos n
  have un (y : ℝ) : κ' n / κ n * (y * κ n) = y * κ' n := by field_simp
  refine Count.controls (u := (s : ℝ) ^ D * κ n) (v := (t : ℝ) ^ D * κ n) w.rich o m big e0 e1 (by positivity) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rwa [← mul_assoc]
  · rwa [un, ← mul_assoc, ← mul_assoc]
  · rwa [un, ← mul_assoc]
  · rw [div_lt_iff₀ this, add_mul, div_mul_cancel₀ _ this.ne', mul_assoc 2, mul_assoc (ε ^ 4)] at hi; exact hi.le

theorem exists_controls (s0 : 0 < s) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) : ∃ δ > 0, ∀ Z, 𝓣.Small 𝒰 δ Z → ∃ Y, 𝓣.Negligible 𝒰 Y ∧
    ∀ M κ', 𝓣.Sharp 𝒰 W Y M κ' → ∀ᶠ n in 𝒰, Controls k ε (κ' n / κ n) ((S * φ.along s W) n) ((M * Z) n) := by
  have neg := g.negligible
  have sD : 0 < (s : ℝ) ^ D := by positivity
  obtain ⟨r, r0 : 0 < r, near⟩ := (eventually_mem_nhdsWithin.and
    ((tendsto_add_rpow s0 D).eventually_lt_const (lt_add_of_pos_right _ (show 0 < ε ^ 2 / 2 * (s : ℝ) ^ D by positivity)))).exists
  refine (w.big (ε := ε ^ 6 / 4) (by positivity) r0).imp fun δ => .imp_right fun h Z z => ?_
  obtain ⟨P, p, cov⟩ := h Z z
  obtain ⟨A, a, add⟩ := w.add r0 s0
  replace z := z.systems
  refine ⟨P * S * A, (p.mul neg).mul a, fun M κ' ⟨m, q, lo, hi⟩ => g.controls w s0 e0 e1 (by by_systems) q (fun t t0 => ?_) ?_⟩
  · rw [mul_right_comm]; exact (lo t0).trans (hullIn_le_mul (by by_systems) q w.rich z (by positivity))
  have o : Systems k 𝒰 (M * (S * φ.along s W)) := by by_systems
  have few : HasFewFunctionsInMean k 𝒰 (P * φ.along r W * (M * (S * φ.along s W))) κ' _ :=
    (hi (add_pos r0 s0)).under ((add.mul_left ((m.mul p).mul neg).systems).congr (by ac_rfl) (by generalize r + s = x; ac_rfl)) q
  have l : 0 ≤ 2 / ε ^ 4 * (s : ℝ) ^ D := by positivity
  refine lt_of_le_of_lt (le_of_tendsto_of_tendsto (tendsto_hullIn (by by_systems) q l)
    ((tendsto_hullIn (X := P * φ.along r W * (M * (S * φ.along s W))) (by by_systems) q l).add_const (ε ^ 2 / 2 * (s : ℝ) ^ D)) ?_) (by linarith [few _ l])
  rw [mul_comm M, mul_assoc Z]
  filter_upwards [cov, o] with n h o
  have := q n
  exact (div_le_iff₀ this).2 ((h _ o _ (by positivity)).trans_eq (by
    rw [add_mul, div_mul_cancel₀ _ this.ne']; congr 1; field_simp; norm_num))

end Good

variable [Complete Ω]

theorem hullIn_le_of_controls (h : ∀ᶠ n in 𝒰, Controls k ε (κ' n / κ n) (S n) (M n)) (e0 : 0 ≤ ε) (p : ∀ n, 0 < κ n) (q : ∀ n, 0 < κ' n) (x : Systems k 𝒰 N) (l : 0 ≤ Λ)
    (s : Systems k 𝒰 S := by by_systems) (m : Systems k 𝒰 M := by by_systems) : hullIn k 𝒰 (M * N) κ' Λ ≤ hullIn k 𝒰 (S * N) κ Λ + 9 * ε * Λ := by
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (m.mul x) q l) ((tendsto_hullIn (s.mul x) p l).add_const _) ?_
  filter_upwards [h, s, m, x] with n h s m x
  have := p n
  have := q n
  have le := h.hull_le (Λ := Λ * κ n) s m e0 (by positivity) x (by positivity)
  rw [show κ' n / κ n * (Λ * κ n) = Λ * κ' n by field_simp] at le
  exact (div_le_iff₀ this).2 (le.trans_eq (by simp only [Pi.mul_apply]; field_simp))

namespace IsRuler
variable (w : 𝓣.IsRuler 𝒰 W)

def absorbingFilter : Filter ((I → Sys Ω) × (I → ℝ)) where
  sets := {U | ∃ Y, 𝓣.Negligible 𝒰 Y ∧ ∀ S κ, 𝓣.Sharp 𝒰 W Y S κ → (S, κ) ∈ U}
  univ_sets := ⟨1, .one, by simp⟩
  sets_of_superset h le := h.imp fun _ h => ⟨h.1, fun S κ s => le (h.2 S κ s)⟩
  inter_sets := fun ⟨Y, y, h⟩ ⟨Z, z, h'⟩ => ⟨_, y.mul z, fun S κ ⟨s, p, lo, hi⟩ =>
    have sharp {X} (x : 𝓣.Negligible 𝒰 X) (u : Under k 𝒰 X (Y * Z)) : 𝓣.Sharp 𝒰 W X S κ :=
      ⟨s, p, lo, fun t0 => (hi t0).under ((u.mul_right (w.systems.along t0)).mul_left s.systems) p⟩
    ⟨h _ _ (sharp y (.self_mul w.rich y.systems z.systems)), h' _ _ (sharp z (.mul_self w.rich z.systems y.systems))⟩⟩

def pads : Filter ((I → Sys Ω) × (I → ℝ)) := (𝓝[>] (0 : ℚ)).bind fun r => w.absorbingFilter.map fun m => (m.1 * φ.along r W, m.2)

theorem eventually_pads {P : (I → Sys Ω) × (I → ℝ) → Prop} : (∀ᶠ p in w.pads, P p) ↔ ∀ᶠ r in 𝓝[>] 0, ∀ᶠ m in w.absorbingFilter, P (m.1 * φ.along r W, m.2) := .rfl

theorem eventually_small (δ) (d : 0 < δ) : ∀ᶠ p in w.pads, 𝓣.Small 𝒰 δ p.1 ∧ ∀ n, 0 < p.2 n :=
  w.eventually_pads.2 <| (w.bounded (δ / 3) (by positivity)).mono fun _ h => ⟨1, .one, fun _ _ s => ⟨(s.negligible _ (by positivity)).mul h, s.pos⟩⟩

theorem eventually_controls (g : 𝓣.Good 𝒰 W S κ) (s0 : 0 < s) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) : ∃ δ > 0, ∀ Z, 𝓣.Small 𝒰 δ Z →
    ∀ᶠ p in w.pads, ∀ᶠ n in 𝒰, Controls k ε (p.2 n / κ n) ((S * φ.along s W) n) ((p.1 * Z) n) := by
  obtain ⟨δ, d, h⟩ := g.exists_controls w s0 e0 e1
  refine ⟨δ / 3, by positivity, fun Z z => w.eventually_pads.2 ((w.bounded (δ / 3) (by positivity)).mono fun r small => ?_)⟩
  simp only [mul_assoc]
  exact h _ (small.mul z)

variable [Unbounded (𝒰 : Filter I)]

instance : w.absorbingFilter.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, y, h⟩ => have ⟨S, κ, s⟩ := w.exists_sharp y; ⟨_, h S κ s⟩

instance : w.pads.NeBot := ⟨fun e => by simpa only [eventually_const] using w.eventually_pads.1 (show ∀ᶠ _ in w.pads, False by simp [e])⟩

theorem eventually_good : ∀ᶠ p in w.pads, ∃ S r, 𝓣.Good 𝒰 W S p.2 ∧ 0 < r ∧ S * φ.along r W = p.1 := by
  obtain ⟨A, a, add⟩ := w.exists_add
  exact w.eventually_pads.2 <| eventually_mem_nhdsWithin.mono fun r r0 => ⟨A, a, fun S κ ⟨s, p, lo, hi⟩ =>
    ⟨S, r, ⟨s, p, lo, fun s0 t0 => (hi (add_pos s0 t0)).under ((add s0 t0).mul_left s.systems) p⟩, r0, rfl⟩⟩

theorem eventually_le (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (θ0 : 0 < θ) : ∃ δ > 0, ∀ Z, 𝓣.Small 𝒰 δ Z →
    ∀ᶠ p in w.pads, hullIn k 𝒰 (p.1 * (Z * N)) p.2 Λ < 𝓣.stableHull 𝒰 W N Λ + θ := by
  obtain ⟨_, _, _, g, r0, -⟩ := w.eventually_good.exists
  obtain ⟨_, ⟨S, κ, s, g, s0, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (by exact ⟨_, _, _, _, g, r0, rfl⟩) (lt_add_of_pos_right (𝓣.stableHull 𝒰 W N Λ) θ0)
  have : ∀ᶠ ε in 𝓝 (0 : ℝ), hullIn k 𝒰 (S * φ.along s W * N) κ Λ + 9 * ε * Λ < 𝓣.stableHull 𝒰 W N Λ + θ :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using lt)
  obtain ⟨ε, lt, e0, e1⟩ := (Eventually.and (nhdsWithin_le_nhds this) (Ioc_mem_nhdsGT one_half_pos)).exists
  refine (w.eventually_controls g s0 e0 e1).imp fun δ => .imp_right fun h Z z => ?_
  filter_upwards [h Z z, w.eventually_small 1 one_pos] with p h ⟨o, q⟩
  rw [← mul_assoc]
  exact (hullIn_le_of_controls h e0.le g.pos q x l (g.negligible.systems.mul (by by_systems)) (o.systems.mul z.systems)).trans_lt lt

theorem tendsto_hull (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : Tendsto (fun p => hullIn k 𝒰 (p.1 * N) p.2 Λ) w.pads (𝓝 (𝓣.stableHull 𝒰 W N Λ)) := by
  refine tendsto_order.2 ⟨fun y lt => w.eventually_good.mono fun p ⟨S, r, g, r0, e⟩ => lt.trans_le (e ▸ g.hull_le w r0 x l), fun y lt => ?_⟩
  obtain ⟨δ, d, h⟩ := w.eventually_le x l (sub_pos.2 lt)
  simpa using h 1 (Negligible.one δ d)

include w

theorem hull_small (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (θ0 : 0 < θ) : ∃ δ > 0, ∀ Z, 𝓣.Small 𝒰 δ Z → 𝓣.stableHull 𝒰 W (Z * N) Λ ≤ 𝓣.stableHull 𝒰 W N Λ + θ :=
  (w.eventually_le x l θ0).imp fun _ => .imp_right fun h Z z => le_of_tendsto (w.tendsto_hull (z.systems.mul x) l) ((h Z z).mono fun _ => le_of_lt)

theorem hull_le_along (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (t0 : 0 < t) :
    (t : ℝ) ^ D * 𝓣.stableHull 𝒰 W N Λ ≤ 𝓣.stableHull 𝒰 W (φ.along t N) ((t : ℝ) ^ D * Λ) := by
  have tD : 0 < (t : ℝ) ^ D := by positivity
  refine ge_of_tendsto (w.tendsto_hull (by by_systems) (by positivity)) (w.eventually_good.mono fun p ⟨S, r, g, r0, e⟩ => ?_)
  have := g.negligible
  have := (g.along w t0).hull_le w (div_pos r0 t0) x l
  rwa [mul_assoc, φ.hullIn_along_mul (inv_pos.2 t0), inv_inv, map_mul, φ.along_along t0 (div_pos r0 t0), mul_div_cancel₀ _ t0.ne',
    hullIn_unit (by by_systems) g.pos tD l, le_div_iff₀' tD, ← mul_assoc, e] at this

theorem hull_along (x : Systems k 𝒰 N) (l : 0 ≤ Λ) (t0 : 0 < t) :
    𝓣.stableHull 𝒰 W (φ.along t N) ((t : ℝ) ^ D * Λ) = (t : ℝ) ^ D * 𝓣.stableHull 𝒰 W N Λ := by
  have tD : 0 < (t : ℝ) ^ D := by positivity
  have := w.hull_le_along (x.along (φ := φ) t0) (mul_nonneg tD.le l) (inv_pos.2 t0)
  rw [φ.along_along (inv_pos.2 t0) t0, inv_mul_cancel₀ t0.ne', φ.along_one, Rat.cast_inv, Real.inv_rpow (by positivity), inv_mul_cancel_left₀ tD.ne',
    inv_mul_le_iff₀ tD] at this
  exact this.antisymm (w.hull_le_along x l t0)

theorem hull_le (x : Systems k 𝒰 N) (t0 : 0 < t) (h : 𝓣.LeUpToNegligible 𝒰 N (φ.along t W)) (l : 0 ≤ Λ) : 𝓣.stableHull 𝒰 W N Λ ≤ (t : ℝ) ^ D := by
  refine le_of_forall_gt_imp_ge_of_dense fun y lt => le_of_tendsto (w.tendsto_hull x l) (w.eventually_pads.2 ?_)
  filter_upwards [self_mem_nhdsWithin, (tendsto_add_rpow t0 D).eventually_le_const lt] with r (r0 : 0 < r) near
  obtain ⟨A, a, u⟩ := (LeUpToNegligible.mul x (w.systems.along r0) (.refl _) h).trans (w.add r0 t0)
  exact ⟨A, a, fun S κ ⟨s, p, _, hi⟩ => le_trans ((((hi (add_pos r0 t0)).under (u.mul_left s.systems) p).congr (mul_assoc ..).symm) Λ l) near⟩

theorem hull_ruler (l : 0 ≤ Λ) : 𝓣.stableHull 𝒰 W W Λ = min 1 Λ := by
  have lim := w.tendsto_hull w.systems l
  refine le_antisymm (le_min (by simpa using w.hull_le w.systems one_pos (by simpa using LeUpToNegligible.refl W) l)
    (le_of_tendsto lim ((w.eventually_small 1 one_pos).mono fun p h => hullIn_le (h.1.systems.mul w.systems) h.2 l)))
    (ge_of_tendsto lim (w.eventually_good.mono fun p ⟨S, r, ⟨s, q, lo, _⟩, r0, e⟩ => ?_))
  have o := s.systems.mul w.systems
  replace lo : 1 ≤ hullIn k 𝒰 (S * W) p.2 1 := by simpa using lo one_pos
  rw [← e, mul_right_comm]
  refine le_trans ?_ (hullIn_le_mul o q w.rich (by by_systems) l)
  obtain h | h := le_total 1 Λ
  · exact min_le_of_left_le (lo.trans (hullIn_mono o q zero_le_one h))
  · exact min_le_of_right_le (by linarith [hullIn_le_add o q l h])

theorem isBase (g : 𝓣.Good 𝒰 W S κ) (x : Systems k 𝒰 N) (eq : ∀ Λ ≥ 0, hullIn k 𝒰 (S * N) κ Λ = 𝓣.stableHull 𝒰 W N Λ)
    (eq' : ∀ s > 0, ∀ Λ ≥ 0, hullIn k 𝒰 (S * (φ.along s W * N)) κ Λ = 𝓣.stableHull 𝒰 W (φ.along s W * N) Λ) : 𝓣.IsBase 𝒰 (𝓣.stableHull 𝒰 W) S κ N := by
  have neg := g.negligible
  have o := neg.systems.mul x
  refine ⟨neg, g.pos, x, eq _, fun {Y σ c Λ} tight sub share corank l => ?_⟩
  obtain rfl | σ0 := (ge_of_tendsto' share fun n => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)).eq_or_lt
  · refine (le_of_tendsto_of_tendsto (eq Λ l ▸ tendsto_hullIn o g.pos l) ((share.mul_const Λ).add corank) ?_).trans_eq (by simp)
    filter_upwards [sub, o] with n s (o : (S n * N n).Over k ⊤)
    have := g.pos n
    have := o.pos
    have c := s.cost_raw_le_size_sub_add_mul_rank (Λ := Λ * κ n) (by positivity)
    rw [o.raw_eq_rank_mul_hull] at c
    simp only [Pi.mul_apply]; field_simp; linarith
  have y := (IsPart.of_tendsto o sub share σ0).systems o
  suffices ∀ L > 0, 𝓣.stableHull 𝒰 W N Λ ≤ σ * 𝓣.stableHull 𝒰 W Y Λ + 𝓣.stableHull 𝒰 W N L / L * Λ + c by
    simpa using ge_of_tendsto (((tight.mul_const Λ).const_add _).add_const c) ((eventually_gt_atTop 0).mono this)
  intro L (L0 : 0 < L)
  refine (le_of_small (f := fun ε => σ * (𝓣.stableHull 𝒰 W Y Λ + ε) + ((8 * ε + (𝓣.stableHull 𝒰 W N L + ε) / L) * Λ +
    (1 + ε) * (𝓣.stableHull 𝒰 W N L + ε - 𝓣.stableHull 𝒰 W N L + c))) (fun ε e0 e1 => ?_) (by fun_prop)).trans_eq (by simp [add_assoc])
  obtain ⟨δ, d, a⟩ := w.hull_small x L0.le e0
  obtain ⟨δ', d', b⟩ := w.hull_small y l e0
  obtain ⟨s, s0 : 0 < s, u, v⟩ := (eventually_mem_nhdsWithin.and ((w.bounded δ d).and (w.bounded δ' d'))).exists
  obtain ⟨η, η0, ctl⟩ := w.eventually_controls g s0 e0 e1
  replace ctl := ctl 1 (Negligible.one η η0)
  simp only [mul_one] at ctl
  have ws := w.systems.along (φ := φ) s0
  grw [← a _ u, ← b _ v, ← eq L L0.le, ← eq' s s0 L L0.le]
  refine le_of_tendsto_of_tendsto (w.tendsto_hull x l) (((w.tendsto_hull (ws.mul y) l).const_mul σ).add_const _) ?_
  filter_upwards [ctl, w.eventually_small 1 one_pos] with p ctl ⟨m, q⟩
  have t := tendsto_hullIn (neg.systems.mul (ws.mul x)) g.pos L0.le
  refine le_of_tendsto_of_tendsto (tendsto_hullIn (m.systems.mul x) q l) ((share.mul (tendsto_hullIn (m.systems.mul (ws.mul y)) q l)).add
    ((((t.div_const L).const_add _).mul_const Λ).add (((t.sub (tendsto_hullIn o g.pos L0.le)).add corank).const_mul _))) ?_
  filter_upwards [ctl, neg.systems, ws, m.systems, x, sub] with n h s ws m x sub
  have := g.pos n
  have := q n
  have := (s.mul x).pos
  refine (div_le_iff₀ (q n)).2 ((Controls.le_of_mul h w.rich s ws m x e0.le (by positivity) sub (by positivity) (mul_pos L0 (g.pos n))).trans_eq ?_)
  simp only [Pi.mul_apply]; field

theorem exists_reads {s : Set (I → Sys Ω)} (c : s.Countable) : ∃ P κ, 𝓣.Negligible 𝒰 P ∧ (∀ n, 0 < κ n) ∧
    ∀ N ∈ s, Systems k 𝒰 N → ∀ Λ ≥ 0, hullIn k 𝒰 (P * N) κ Λ = 𝓣.stableHull 𝒰 W N Λ := by
  have le := Ultrafilter.of_le w.pads
  obtain ⟨P, κ, neg, p, h⟩ := exists_limit (𝓣 := 𝓣) (𝒰 := 𝒰) (S := Prod.fst) (μ := Prod.snd) _ (fun δ d => le (w.eventually_small δ d)) c
  exact ⟨P, κ, neg, p, fun N m x Λ l => tendsto_nhds_unique (h N m x Λ l) ((w.tendsto_hull x l).mono_left le)⟩

end IsRuler
end Smallness
end FormsAsCovers.Powers
