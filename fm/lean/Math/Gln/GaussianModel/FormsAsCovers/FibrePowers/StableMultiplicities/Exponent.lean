import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Finite
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Layer

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {S X W Z : I → Sys Ω} {κ : I → ℝ} {K u v : ℝ}
  {r s t : ℚ}

theorem tendsto_cast_zero : Tendsto (fun s : ℚ => (s : ℝ)) (𝓝[>] 0) (𝓝 0) := (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds

theorem tendsto_add_rpow (p : 0 < t) (D : ℝ) : Tendsto (fun s : ℚ => ((s + t : ℚ) : ℝ) ^ D) (𝓝[>] 0) (𝓝 ((t : ℝ) ^ D)) := by
  simpa using (tendsto_cast_zero.add_const (t : ℝ)).rpow_const (p := D) (.inl (by simpa using p.ne'))

namespace Smallness

variable (𝓣 𝒰 W) in
def dim : ℝ := sInf {e | 0 ≤ e ∧ ∃ x : ℚ, 1 < x ∧ 𝓣.Ratio 𝒰 W 1 x (x ^ e)}

local notation "D" => dim 𝓣 𝒰 W

theorem dim_nonneg : 0 ≤ D := Real.sInf_nonneg fun _ h => h.1

theorem Ratio.logb (h : 𝓣.Ratio 𝒰 W 1 t K) (l : 1 < t) (o : 1 ≤ K) : 0 ≤ Real.logb t K ∧ ∃ x : ℚ, 1 < x ∧ 𝓣.Ratio 𝒰 W 1 x (x ^ Real.logb t K) := by
  have l' : (1 : ℝ) < t := mod_cast l
  exact ⟨Real.logb_nonneg l' o, t, l, by rwa [Real.rpow_logb (by linarith) l'.ne' (by linarith)]⟩

theorem Ratio.le (h : 𝓣.Ratio 𝒰 W s t K) (p : 0 < s) (l : s < t) (o : 1 ≤ K) : (t : ℝ) ^ D / (s : ℝ) ^ D ≤ K := by
  have q := p.trans l
  have big := (one_lt_div p).2 l
  have := h.scale (inv_pos.2 p) p q
  rw [inv_mul_cancel₀ p.ne', inv_mul_eq_div] at this
  rw [← Real.div_rpow (by positivity) (by positivity), ← Rat.cast_div, ← Real.le_logb_iff_rpow_le (mod_cast big) (by linarith)]
  exact csInf_le ⟨0, fun _ h => h.1⟩ (this.logb big o)

namespace IsRuler
variable [Complete Ω] (w : 𝓣.IsRuler 𝒰 W)
include w

theorem ratio_of_part (neg : 𝓣.Negligible 𝒰 S) (a : 0 < s) (b : 0 < t) (p : ∀ n, 0 < κ n) (part : IsPart k 𝒰 X (S * φ.along s W))
    (f : HasFewFunctionsInMean k 𝒰 (X * φ.along t W) κ v) (K0 : 0 < K) (u0 : 0 ≤ u) (lt : v / K < hullIn k 𝒰 X κ u) : 𝓣.Ratio 𝒰 W s t K := by
  have x := part.systems (by by_systems)
  replace u0 : 0 < u := (div_nonneg f.nonneg K0.le).trans_lt (lt.trans_le (hullIn_le x p u0))
  obtain ⟨P, z, h⟩ := w.part neg a
  obtain ⟨c, c0, l⟩ := exists_pos_mul_lt (sub_pos.2 lt) u
  refine ⟨P, z, fun C κ' _ y p' few => f.petridis w.rich p p' K0 u0 c0 (by linarith) fun Y sub => ?_⟩
  have i : IsPart k 𝒰 Y X := ⟨c, c0, sub⟩
  have := i.systems x
  exact few.under ((h Y (i.trans part)).mul_right y) p'

theorem expands (neg : 𝓣.Negligible 𝒰 S) (a : 0 < s) (l : s < t) (p : ∀ n, 0 < κ n) :
    Expands k 𝒰 (S * φ.along s W) (φ.along t W) κ ((t : ℝ) ^ D / (s : ℝ) ^ D) := fun X part v f u u0 => by
  have b := a.trans l
  have x := part.systems (by by_systems)
  obtain e | pos := (hullIn_nonneg x p u0.le).eq_or_lt
  · simpa [← e] using f.nonneg
  refine (le_div_iff₀ pos).1 (le_of_forall_gt_imp_ge_of_dense fun K lt => ?_)
  have o : 1 ≤ K := ((one_le_div pos).2 (f.left w.rich p x (by by_systems) u u0.le)).trans lt.le
  exact (w.ratio_of_part neg a b p part f (by linarith) u0.le ((div_lt_comm₀ pos (by linarith)).1 lt)).le a l o

theorem le_rpow {f : ℚ → ℝ} (h : ∀ {s t K}, 0 < s → 0 < t → 𝓣.Ratio 𝒰 W s t K → f t ≤ K * f s) (pos : 0 < f 1) (l : 1 < t) (K0 : 0 < K)
    (step : ∀ s > 0, K * f s ≤ f (s * t)) : K ≤ (t : ℝ) ^ D := by
  have t0 := one_pos.trans l
  rw [← Real.logb_le_iff_le_rpow (mod_cast l) K0]
  obtain ⟨_, o, two⟩ := w.exists_ratio one_pos two_pos
  refine le_csInf ⟨_, two.logb one_lt_two o⟩ fun e ⟨e0, y, y1, r⟩ => (Real.logb_le_iff_le_rpow (mod_cast l) K0).2 (not_lt.1 fun lt => ?_)
  have y0 := one_pos.trans y1
  have up (j : ℕ) : f (y ^ j) ≤ ((y : ℝ) ^ e) ^ j * f 1 := by
    induction j with
    | zero => simp
    | succ j ih => grw [pow_succ, h (by positivity) (by positivity) (r.scale (pow_pos y0 j) one_pos y0), mul_one, ih]; exact le_of_eq (by ring)
  have low (j : ℕ) : K ^ j * f 1 ≤ f (t ^ j) := by
    induction j with
    | zero => simp
    | succ j ih => grw [pow_succ t, ← step _ (pow_pos t0 j), ← ih]; exact le_of_eq (by ring)
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt ((y : ℝ) ^ e) ((one_lt_div (by positivity)).2 lt)
  obtain ⟨i, a, b⟩ := exists_nat_pow_near (one_le_pow₀ l.le (n := j)) y1
  have c : ((y : ℝ) ^ e) ^ i ≤ ((t : ℝ) ^ e) ^ j := by
    rw [Real.rpow_pow_comm (by positivity), Real.rpow_pow_comm (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (mod_cast a) e0
  rw [div_pow, lt_div_iff₀ (by positivity)] at big
  refine big.not_ge (le_of_mul_le_mul_right ?_ pos)
  linear_combination low j + h (by positivity) (by positivity) (w.ratio_one (pow_pos t0 j) b.le) + up (i + 1) + (y : ℝ) ^ e * f 1 * c

variable [Unbounded (𝒰 : Filter I)]

theorem exists_add : ∃ A, 𝓣.Negligible 𝒰 A ∧ ∀ {s t}, 0 < s → 0 < t → Under k 𝒰 (φ.along s W * φ.along t W) (A * φ.along (s + t) W) := by
  choose P neg h using fun a : {a : ℚ × ℚ // 0 < a.1 ∧ 0 < a.2} => w.add a.2.1 a.2.2
  exact (exists_above w.rich neg).imp fun A u => ⟨u.1, fun {s t} p q => (h ⟨(s, t), p, q⟩).trans ((u.2 _).mul_right (w.systems.along (add_pos p q)))⟩

theorem exists_power (z : 𝓣.Negligible 𝒰 Z) : ∃ S κ m, 𝓣.Negligible 𝒰 S ∧ (∀ n, 0 < κ n) ∧ 0 < hullIn k 𝒰 (S * W) κ 1 ∧ ∀ t > (0 : ℚ),
    IsLeast {v | HasFewFunctionsInMean k 𝒰 (S * φ.along t W) κ v} ((t : ℝ) ^ D * m) ∧ (∀ s > 0, HasFewFunctionsInMean k 𝒰 (S * φ.along s W * φ.along t W) κ (((s + t : ℚ) : ℝ) ^ D * m)) ∧
      ∀ Λ ≥ 0, hullIn k 𝒰 (S * (Z * φ.along t W)) κ Λ ≤ hullIn k 𝒰 (S * φ.along t W) κ Λ := by
  obtain ⟨U, u, univ⟩ := w.exists_universal
  obtain ⟨A, a, add⟩ := w.exists_add
  obtain ⟨S, κ, v, neg, p, few, pos, all⟩ := w.exists_absorbing ((z.mul u).mul a)
  have abs {Y Y' t} (y : 𝓣.Negligible 𝒰 Y) (y' : 𝓣.Negligible 𝒰 Y') (e : Y * Y' = Z * U * A) (q : 0 < t) (Λ) (l : 0 ≤ Λ) :
      hullIn k 𝒰 (S * (Y * φ.along t W)) κ Λ ≤ hullIn k 𝒰 (S * φ.along t W) κ Λ := by
    rw [← all t q Λ l, ← e, mul_right_comm Y, ← mul_assoc S _ Y']; exact hullIn_le_mul (by by_systems) p w.rich y'.systems l
  have move {s t K v} (s0 : 0 < s) (r : 𝓣.Ratio 𝒰 W s t K) (f : HasFewFunctionsInMean k 𝒰 (S * φ.along s W) κ v) : HasFewFunctionsInMean k 𝒰 (S * φ.along t W) κ (K * v) :=
    (univ s0 r S κ v neg.systems p (mul_comm S _ ▸ fun Λ l => (abs u (z.mul a) (by ac_rfl) s0 Λ l).trans (f Λ l))).congr (mul_comm ..)
  have (t) (q : 0 < t) : ∃ m, IsLeast {v | HasFewFunctionsInMean k 𝒰 (S * φ.along t W) κ v} m := by
    obtain ⟨K, -, r⟩ := w.exists_ratio one_pos q
    exact ⟨_, (move one_pos r (by simpa using few)).mean, fun _ => HasFewFunctionsInMean.mean_le⟩
  choose! f least using this
  have ratio {s t K} (s0 : 0 < s) (t0 : 0 < t) (r : 𝓣.Ratio 𝒰 W s t K) : f t ≤ K * f s := (least t t0).2 (move s0 r (least s s0).1)
  have f0 {t} (q : 0 < t) : 0 < f t := by
    obtain ⟨K, o, r⟩ := w.exists_ratio q one_pos
    exact pos_of_mul_pos_right (pos.trans_le (le_trans (by simpa using (least 1 one_pos).1 1 zero_le_one) (ratio q one_pos r))) (by linarith)
  have sum {s t} (s0 : 0 < s) (t0 : 0 < t) : HasFewFunctionsInMean k 𝒰 (S * φ.along s W * φ.along t W) κ (f (s + t)) := by
    rw [mul_assoc]
    exact HasFewFunctionsInMean.under (fun Λ l => (abs a (z.mul u) (by ac_rfl) (add_pos s0 t0) Λ l).trans ((least _ (add_pos s0 t0)).1 Λ l)) ((add s0 t0).mul_left neg.systems) p
  have conv {s t K} (s0 : 0 < s) (t0 : 0 < t) (K0 : 0 < K) (lt : f (s + t) < K * f s) : 𝓣.Ratio 𝒰 W s t K := by
    by_contra h
    exact ((div_lt_iff₀' K0).2 lt).not_ge ((least s s0).2 fun Λ l => not_lt.1 fun big =>
      h (w.ratio_of_part neg s0 t0 p (.refl (by by_systems)) (sum s0 t0) K0 l big))
  have low {s t : ℚ} (s0 : 0 < s) (l : s < t) : (t : ℝ) ^ D / (s : ℝ) ^ D ≤ f (s + t) / f s := le_of_forall_gt_imp_ge_of_dense fun K lt => by
    have t0 := s0.trans l
    have o : 1 ≤ K := ((one_le_div (f0 s0)).2 (by simpa using ratio (add_pos s0 t0) s0 (w.ratio_one s0 (by linarith)))).trans lt.le
    exact (conv s0 t0 (by linarith) ((div_lt_iff₀ (f0 s0)).1 lt)).le s0 l o
  have up {s t} (s0 : 0 < s) (t0 : 0 < t) : f t / f s ≤ ((s + t : ℚ) : ℝ) ^ D / (s : ℝ) ^ D := by
    rw [← Real.div_rpow (by positivity) (by positivity), ← Rat.cast_div]
    refine w.le_rpow ratio (f0 one_pos) ((one_lt_div s0).2 (by linarith)) (div_pos (f0 t0) (f0 s0)) fun r (r0 : 0 < r) =>
      (le_div_iff₀ (f0 r0)).1 (le_of_forall_gt_imp_ge_of_dense fun K lt => (div_le_iff₀ (f0 s0)).2 (ratio s0 t0 ?_))
    rw [show r * ((s + t) / s) = r + r * t / s by field_simp] at lt
    convert (conv r0 (by positivity) ((div_pos (f0 (by positivity)) (f0 r0)).trans lt) ((div_lt_iff₀ (f0 r0)).1 lt)).scale (div_pos s0 r0) r0 (by positivity)
      using 1 <;> field_simp
  have law {r t : ℚ} (r0 : 0 < r) (t0 : 0 < t) : (r : ℝ) ^ D * f t ≤ (t : ℝ) ^ D * f r := by
    have lim := (tendsto_cast_zero.const_sub (r : ℝ)).rpow_const (.inr (dim_nonneg (𝓣 := 𝓣) (𝒰 := 𝒰) (W := W)))
    rw [sub_zero] at lim
    refine le_of_tendsto_of_tendsto (lim.mul_const _) ((tendsto_add_rpow t0 _).mul_const _) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos r0)] with s ⟨s0, l⟩
    have := f0 s0
    have := f0 t0
    have := f0 r0
    have a := low (t := r - s) s0 (by linarith)
    rw [add_sub_cancel, Rat.cast_sub] at a
    have b := mul_le_mul a (up s0 t0) (by positivity) (by positivity)
    rwa [div_mul_div_comm, div_mul_div_comm, mul_comm (f s), div_le_div_iff_of_pos_right (by positivity), mul_comm (f r)] at b
  have eq {t} (t0 : 0 < t) : f t = (t : ℝ) ^ D * f 1 := by simpa using (law one_pos t0).antisymm (law t0 one_pos)
  exact ⟨S, κ, f 1, neg, p, pos, fun t t0 => ⟨eq t0 ▸ least t t0, fun s s0 => eq (add_pos s0 t0) ▸ sum s0 t0, abs z (u.mul a) (by ac_rfl) t0⟩⟩

end IsRuler
end Smallness
end FormsAsCovers.Powers
