import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.VolumeHomogeneity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.VolumeNormalisation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Robustness Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal

variable {P ι : Type} [Divisors P] {d e k m : ℕ} [NeZero d] [NeZero e] {X : Summit.Model P d} {H : (convex P).Convex} {R Z : Deg H} {far : Bool}

def weight (k m : ℕ) (b : ℝ × ℝ) : ℝ := b.2 ^ m * b.1 ^ k

theorem weight_pos (k m) {b : ℝ × ℝ} (h : 0 < b.1 ∧ 0 < b.2) : 0 < weight k m b := mul_pos (pow_pos h.2 m) (pow_pos h.1 k)

set_option maxHeartbeats 1600000 in
theorem hasVolumes [NeZero m] {W : Widths X far} {Q : ℕ → P → ℝ} (deg : ∀ j, Q j ∈ Deg H ∧ W.W j ∈ Deg H) (cv : ∀ j, IsConvex (Q j)) (mono : Monotone Q) (dim : e + k + m = d) (cZ : Cvx Z)
    (cR : Cvx R) (R0 : 0 ≤ R.1) (base : Order X m Z) (one : ∀ j, ∀ t ≥ (0 : ℝ), ∀ ε ≥ (0 : ℝ), Order X (e + m) (t • Q j + ε • W.W j + Z))
    (two : Order X (k + m) ↑(R + Z))
    (big : ∃ j, ∃ v > 0, ∀ᶠ N : ℝ in atTop, v ≤ X.vol (Q j + R + N • Z) / N ^ m)
    {j₀} (close : ∀ i, Polarises.GenericFibreLe X (R + Z) ⟨_, (deg i).1⟩ ((2 : ℝ) • ⟨_, (deg j₀).1⟩))
    (narrow : ∃ C > (0 : ℝ), ∀ i, ∃ j, Polarises.GenericFibreLe X (R + Z) ⟨_, (deg i).2⟩ (C • ⟨_, (deg j).1⟩)) {c : LevelIndexing ι} {𝒰 : Ultrafilter (ι × ℕ)} (runs : c.Runs (𝒰.map Prod.fst))
    (nested : ∀ p : ι × ℕ → Prop, (∀ᶠ i in 𝒰.map Prod.fst, ∀ᶠ n in late, p (i, n)) → ∀ᶠ q in 𝒰, p q) {N : ι × ℕ → ℝ} (top : ∀ i, Tendsto (N ⟨i, ·⟩) late atTop)
    {w : ι → Deg H} (cw : ∀ i, Cvx (w i) ∧ 0 ≤ (w i).1) (small : ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒰.map Prod.fst, (w i).1 ≤ ε • (W.W (c.idx i) + R)) {b : ℝ × ℝ} {y : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) :
    ∃ μ ≤ 2 ^ d * weight k m b, HasVolumes e W Q c.fst 𝒰 (fun q => ↑(b.1 • R + b.2 • N q • Z + y • w q.1)) (fun q => X.vol (Q j₀ + ↑(R + N q • Z) + ↑(w q.1))) μ := by
  let Q' j : Deg H := ⟨_, (deg j).1⟩; let W' j : Deg H := ⟨_, (deg j).2⟩
  have cQ (j) : Cvx (Q' j) := cv j
  have cW (j) : Cvx (W' j) := W.convex j
  choose v inner using fun j => exists_volume dim cZ cR (cQ j) base (by simpa using one j 1 zero_le_one 0 le_rfl) two
  have cvx (j) {t b N : ℝ} (t0 : 0 ≤ t) (b0 : 0 ≤ b) (N0 : 0 ≤ N) := (((cQ j).smul t0).add (cR.smul b0)).add (cZ.smul N0)
  have own (j) := inner j 1 zero_le_one 1 one_pos 1 one_pos 0
  simp only [one_pow, one_mul, one_smul, add_zero] at own
  have le {a : Deg H} {j} {t u : ℝ} (ca : Cvx a) (t0 : 0 ≤ t) (h : Polarises.GenericFibreLe X (R + Z) a (t • Q' j))
      (lim : ∀ b > (0 : ℝ), Tendsto (fun N : ℝ => X.vol ↑((1 : ℝ) • a + b • R + (1 * N + 0) • Z) / N ^ m) atTop (𝓝 (1 ^ m * (b ^ k * (1 ^ e * u))))) : u ≤ t ^ e * v j := by
    obtain ⟨n, z, h⟩ := h 1 one_pos
    refine le_of_le_of_eq (ge_of_tendsto (((((tendsto_const_nhds (x := n)).div_atTop tendsto_id).const_add 1).pow k).mul_const (t ^ e * v j))
      ((eventually_gt_atTop 0).mono fun b p => ?_)) (by simp)
    rw [id, one_add_div p.ne', div_pow, div_mul_eq_mul_div, le_div_iff₀' (pow_pos p k)]
    simpa only [one_pow, one_mul] using le_of_tendsto_of_tendsto (lim b p) (inner j t t0 (b + n) (by positivity) 1 one_pos n) ((eventually_ge_atTop 0).mono fun N l =>
      div_le_div_of_nonneg_right (Effective.vol_le (h.mono (le_of_eq (by push_cast; module))) (((ca.smul zero_le_one).add (cR.smul p.le)).add (cZ.smul (by positivity)))
        (cvx j t0 (by positivity) (by positivity))) (by positivity))
  have twice (i) := le (cQ i) zero_le_two (close i) fun b p => inner i 1 zero_le_one b p 1 one_pos 0
  have bdd : BddAbove (.range v) := ⟨_, Set.forall_mem_range.2 twice⟩
  obtain ⟨C, C0, narrow⟩ := narrow
  set L := ⨆ j, v j
  have L0 : 0 < L := let ⟨j, _, z, l⟩ := big; z.trans_le ((ge_of_tendsto (own j) l).trans (le_ciSup bdd j))
  let V (b : ℝ × ℝ) (y : ℝ) (D : P → ℝ) (q : ι × ℕ) := X.vol (D + ↑(b.1 • R + b.2 • N q • Z + y • w q.1)) / N q ^ m
  have rest {b : ℝ × ℝ} {y N : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) (z : 0 ≤ N) (i) := ((cR.smul b0.1.le).add ((cZ.smul z).smul b0.2.le)).add ((cw i).1.smul y0.le)
  have up {b : ℝ × ℝ} {y t r : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) (t0 : 0 ≤ t) (lt : weight k m b * (t ^ e * L) < r) :
      ∀ᶠ ε : ℝ in 𝓝 0, 0 ≤ ε → ∀ᶠ q in 𝒰, V b y (t • Q (c.idx q.1) + ε • W.W (c.idx q.1)) q < r := by
    obtain ⟨δ, z, lt⟩ := ((Continuous.tendsto' (f := fun δ : ℝ => b.2 ^ m * ((b.1 + δ) ^ k * ((t + δ * C) ^ e * L))) (by fun_prop) 0 _
      (by simp [weight, mul_assoc])).eventually_lt_const lt).exists_gt
    filter_upwards [eventually_lt_nhds z] with ε l ε0
    refine nested _ ((small _ (div_pos (sub_pos.2 l) y0)).mono fun i small => ?_)
    obtain ⟨j, narrow⟩ := narrow (c.idx i)
    have := b0.1; have := b0.2
    have t1 : 0 ≤ t + δ * C := by positivity
    have ca := ((cQ (c.idx i)).smul t0).add ((cW (c.idx i)).smul z.le)
    obtain ⟨u, lim⟩ := exists_volume dim cZ cR ca base (one _ t t0 δ z.le) two
    have high := (le (j := max (c.idx i) j) ca t1 (fun s p => (((Polarises.le_of_le (le_refl (t • Q' (c.idx i)).1)).add (narrow.smul z)) s p).imp fun _ => .imp_right (·.mono (by
      push_cast; rw [add_smul, mul_smul]; gcongr <;> exact mono (by simp)))) fun b p => lim 1 zero_le_one b p 1 one_pos 0).trans
        (mul_le_mul_of_nonneg_left (le_ciSup bdd _) (by positivity))
    filter_upwards [((lim 1 zero_le_one _ (add_pos b0.1 z) _ b0.2 0).comp (top i)).eventually_lt_const (lt.trans_le' (by rw [one_pow, one_mul]; gcongr)),
      (top i).eventually_ge_atTop 0] with s lt N0
    refine lt.trans_le' (div_le_div_of_nonneg_right (Free.vol_mono X ((((cQ (c.idx i)).smul t0).add ((cW (c.idx i)).smul ε0)).add (rest b0 y0 N0 i))
      (((ca.smul zero_le_one).add (cR.smul (by positivity))).add (cZ.smul (by positivity))) fun p => ?_) (by positivity))
    have := mul_le_mul_of_nonneg_left (small p) y0.le
    dsimp [Q', W'] at this ⊢
    rw [← mul_assoc, mul_div_cancel₀ _ y0.ne'] at this
    linarith [mul_nonneg ε0 (R0 p)]
  have lower {b : ℝ × ℝ} {y t r : ℝ} {j} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) (t0 : 0 < t) (lt : r < b.2 ^ m * (b.1 ^ k * (t ^ e * v j))) (D : ι → Deg H)
      (h : ∀ᶠ i in 𝒰.map Prod.fst, Cvx (D i) ∧ t • Q j ≤ (D i).1) : ∀ᶠ q in 𝒰, r < V b y (D q.1) q := by
    have := b0.2
    refine nested _ (h.mono fun i h => ?_)
    filter_upwards [((inner j t t0.le _ b0.1 _ b0.2 0).comp (top i)).eventually_const_lt lt, (top i).eventually_ge_atTop 0] with s lt N0
    refine lt.trans_le (div_le_div_of_nonneg_right (Free.vol_mono X (cvx j t0.le b0.1.le (by positivity)) (h.1.add (rest b0 y0 N0 i)) fun p => ?_) (by positivity))
    have := h.2 p
    dsimp [Q'] at this ⊢; linarith [mul_nonneg y0.le ((cw i).2 p)]
  have low {b : ℝ × ℝ} {y t r : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) (t0 : 0 < t) (lt : r < weight k m b * (t ^ e * L)) :
      ∃ j, ∀ D : ι → Deg H, (∀ᶠ i in 𝒰.map Prod.fst, Cvx (D i) ∧ t • Q j ≤ (D i).1) → ∀ᶠ q in 𝒰, r < V b y (D q.1) q := by
    have := weight_pos k m b0
    rw [← mul_assoc, ← div_lt_iff₀' (by positivity)] at lt
    exact (exists_lt_of_lt_ciSup lt).imp fun j lt => lower b0 y0 t0 (by rwa [div_lt_iff₀' (by positivity), mul_assoc, weight, mul_assoc] at lt)
  have rows {b : ℝ × ℝ} {y t : ℝ} (b0 : 0 < b.1 ∧ 0 < b.2) (y0 : 0 < y) (t0 : 0 < t) : Tendsto (fun q => V b y (t • Q (c.idx q.1)) q) 𝒰 (𝓝 (weight k m b * (t ^ e * L))) := tendsto_order.2
    ⟨fun r lt => let ⟨j, h⟩ := low b0 y0 t0 lt; h (fun i => t • Q' (c.idx i)) ((runs.later fun _ => j).mono fun i l => ⟨(cQ _).smul t0.le, smul_le_smul_of_nonneg_left (mono l) t0.le⟩),
      fun r lt => by simpa only [zero_smul, add_zero] using (up b0 y0 t0.le lt).self_of_nhds le_rfl⟩
  have unit := rows (b := 1) ⟨one_pos, one_pos⟩ one_pos one_pos
  simp only [weight, Prod.fst_one, Prod.snd_one, one_pow, one_mul] at unit
  have N0 : ∀ᶠ q in 𝒰, 0 < N q := nested _ (.of_forall fun i => (top i).eventually_gt_atTop 0)
  have ratio := N0.mono fun q z (D) => show V b y D q / V 1 1 ((1 : ℝ) • Q (c.idx q.1)) q = X.vol (D + ↑(b.1 • R + b.2 • N q • Z + y • w q.1)) / X.vol (Q (c.idx q.1) + ↑(R + N q • Z) + ↑(w q.1)) by
    simp only [V, Prod.fst_one, Prod.snd_one, one_smul, Submodule.coe_add, add_assoc, div_div_div_cancel_right₀ (pow_pos z _).ne']
  have lim {t : ℝ} (z : 0 < t) := ultralimit_eq_iff_tendsto.2 (ENNReal.tendsto_ofReal (((rows b0 y0 z).div unit L0.ne').congr' (ratio.mono fun _ h => h _)))
  simp only [← mul_assoc, mul_div_cancel_right₀ _ L0.ne', ENNReal.ofReal_mul (weight_pos k m b0).le] at lim
  have large : L < 2 ^ d * v j₀ := (ciSup_le twice).trans_lt (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two (by have := NeZero.ne m; omega))
    (pos_of_mul_pos_right (L0.trans_le (ciSup_le twice)) (by positivity)))
  refine HasVolumes.rescale (v := fun q => X.vol (Q (c.idx q.1) + ↑(R + N q • Z) + ↑(w q.1))) ?_ (by
    obtain ⟨r, l, u⟩ := exists_between ((div_lt_iff₀' (by positivity)).2 large)
    filter_upwards [N0, (runs.later fun _ => j₀ : ∀ᶠ q : ι × ℕ in 𝒰, j₀ ≤ c.idx q.1), unit.eventually_lt_const ((div_lt_iff₀' (by positivity)).1 l),
      lower (b := 1) (j := j₀) (r := r) ⟨one_pos, one_pos⟩ one_pos one_pos (by simpa using u) (fun _ => Q' j₀) (.of_forall fun _ => ⟨cQ _, (one_smul ..).le⟩)] with q z late high low
    simp only [V, Prod.fst_one, Prod.snd_one, one_smul, Submodule.coe_add _ (w _), ← add_assoc] at high low
    exact ⟨(div_pos_iff_of_pos_right (pow_pos z m)).1 ((l.trans low).trans' (by positivity)), Free.vol_mono X (((cQ j₀).add (cR.add (cZ.smul z.le))).add (cw _).1)
      (((cQ _).add (cR.add (cZ.smul z.le))).add (cw _).1) (add_le_add (add_le_add (mono late) le_rfl) le_rfl),
      (div_le_div_iff_of_pos_right (pow_pos z m)).1 (high.le.trans ((mul_le_mul_of_nonneg_left low.le (by positivity)).trans (mul_div_assoc ..).ge))⟩)
  refine ⟨weight_pos k m b0, ⟨fun z => (lim (Rat.cast_pos.2 z)).ge, fun {t} z => tendsto_order.2 ⟨fun r lt => ?_, fun r lt => ?_⟩⟩, fun {t r} z lt => ?_⟩
  · have z : (0 : ℝ) < t := Rat.cast_pos.2 (z.lt_of_ne' fun k => by simp [k, NeZero.ne e] at lt)
    refine eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => lt.trans_le ((lim z).ge.trans (ultralimit_mono (N0.mono fun q l => ENNReal.ofReal_le_ofReal ?_)))
    have x := ((cR.smul b0.1.le).add ((cZ.smul l.le).smul b0.2.le)).add ((cw q.1).1.smul y0.le)
    exact div_le_div_of_nonneg_right (vol_le X (b := (t : ℝ) • Q' (c.idx q.1) + ε • W' (c.idx q.1) + (b.1 • R + b.2 • N q • Z + y • w q.1)) (((cQ (c.idx q.1)).smul z.le).add x) ((cW (c.idx q.1)).smul p.le).congr)
      (Free.vol_nonneg X (((cQ _).add (cR.add (cZ.smul l.le))).add (cw _).1))
  · rw [← ENNReal.ofReal_mul (weight_pos k m b0).le] at lt
    obtain ⟨s, -, lt, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
    obtain ⟨x, lt, l⟩ := exists_between (mul_lt_mul_of_pos_right (ENNReal.ofReal_lt_ofReal_iff'.1 lt).1 L0)
    filter_upwards [nhdsWithin_le_nhds (up b0 y0 (Rat.cast_nonneg.2 z) ((mul_assoc ..).symm.trans_lt lt)), self_mem_nhdsWithin] with ε h p
    refine k.trans_le' (ultralimit_le ?_)
    filter_upwards [h (le_of_lt p), ratio, unit.eventually_const_lt L0, (unit.const_mul s).eventually_const_le l] with q h eq z l
    exact ENNReal.ofReal_le_ofReal ((eq _).ge.trans ((div_le_iff₀ z).2 (h.le.trans l)))
  obtain ⟨x, l, lt⟩ := exists_between (mul_lt_mul_of_pos_right lt L0)
  refine (low b0 y0 (Rat.cast_pos.2 z) (lt.trans_eq (mul_assoc ..))).imp fun j h => ?_
  filter_upwards [h (fun _ => (t : ℝ) • Q' j) (.of_forall fun _ => ⟨(cQ j).smul (by positivity), le_rfl⟩), ratio, unit.eventually_const_lt L0, (unit.const_mul r).eventually_lt_const l] with q h eq z l
  exact ((lt_div_iff₀ z).2 (l.trans h)).trans_eq (eq _)


end FormsAsCovers.Summit.Far.Halves
