import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Mean

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} {N M P W Z : I → Sys Ω} {κ : I → ℝ} {K K' c v : ℝ}
  {r s t : ℚ}

theorem negligible_unit_of_finite_mean (c0 : 0 < c) (p : ∀ n, 0 < κ n) (x : Systems k 𝒰 N := by by_systems) : HasFewFunctionsInMean k 𝒰 N (fun n => c * κ n) v ↔ HasFewFunctionsInMean k 𝒰 N κ (c * v) := by
  refine ⟨fun h Λ (l : 0 ≤ Λ) => ?_, fun h Λ (l : 0 ≤ Λ) => ?_⟩
  · have := h (Λ / c) (by positivity)
    rwa [hullIn_unit x p c0 (by positivity), mul_div_cancel₀ _ c0.ne', div_le_iff₀' c0] at this
  · rw [hullIn_unit x p c0 l, div_le_iff₀' c0]; exact h _ (by positivity)

theorem Flow.hullIn_along_mul (φ : Flow k) (p : 0 < t) (N M : I → Sys Ω) : hullIn k 𝒰 (φ.along t N * M) = hullIn k 𝒰 (N * φ.along t⁻¹ M) := by
  rw [← φ.hullIn_along p (N * _), map_mul, φ.along_along_inv p]

variable (k 𝒰) in
def MeanMultiplicityLeCost (N M : I → Sys Ω) (K : ℝ) : Prop := ∀ C κ v, Systems k 𝒰 C → (∀ n, 0 < κ n) → HasFewFunctionsInMean k 𝒰 (M * C) κ v → HasFewFunctionsInMean k 𝒰 (N * C) κ (K * v)

namespace MeanMultiplicityLeCost

theorem trans (h : MeanMultiplicityLeCost k 𝒰 N M K) (h' : MeanMultiplicityLeCost k 𝒰 M P K') : MeanMultiplicityLeCost k 𝒰 N P (K * K') := fun C κ v c p f => mul_assoc K K' v ▸ h C κ _ c p (h' C κ v c p f)

theorem mono (h : MeanMultiplicityLeCost k 𝒰 N M K) (l : K ≤ K') : MeanMultiplicityLeCost k 𝒰 N M K' := fun C κ v c p f => (h C κ v c p f).mono (mul_le_mul_of_nonneg_right l f.nonneg)

theorem mul_left (h : MeanMultiplicityLeCost k 𝒰 N M K) (z : Systems k 𝒰 Z) : MeanMultiplicityLeCost k 𝒰 (Z * N) (Z * M) K := fun C κ v c p f =>
  (h (Z * C) κ v (z.mul c) p (f.congr (by ac_rfl))).congr (by ac_rfl)

theorem of_under (u : Under k 𝒰 N M) (x : Systems k 𝒰 N := by by_systems) (y : Systems k 𝒰 M := by by_systems) : MeanMultiplicityLeCost k 𝒰 N M 1 := fun C κ v c p f => by
  rw [one_mul]; exact f.under (u.mul_right c) p

theorem along (h : MeanMultiplicityLeCost k 𝒰 N M K) (q : 0 < t) : MeanMultiplicityLeCost k 𝒰 (φ.along t N) (φ.along t M) K := fun C κ v c p => by
  simpa only [HasFewFunctionsInMean, φ.hullIn_along_mul q] using h (φ.along t⁻¹ C) κ v (by by_systems) p

end MeanMultiplicityLeCost

namespace Smallness

variable (𝓣 𝒰 W) in
def Ratio (s t : ℚ) (K : ℝ) : Prop := ∃ Z, 𝓣.Negligible 𝒰 Z ∧ MeanMultiplicityLeCost k 𝒰 (φ.along t W) (Z * φ.along s W) K

theorem Ratio.trans : 𝓣.Ratio 𝒰 W r s K → 𝓣.Ratio 𝒰 W s t K' → 𝓣.Ratio 𝒰 W r t (K' * K)
  | ⟨Z, z, h⟩, ⟨Y, y, h'⟩ => ⟨Y * Z, y.mul z, mul_assoc Y Z _ ▸ h'.trans (h.mul_left y.systems)⟩

theorem Ratio.mono (h : 𝓣.Ratio 𝒰 W s t K) (l : K ≤ K') : 𝓣.Ratio 𝒰 W s t K' := h.imp fun _ h => ⟨h.1, h.2.mono l⟩

theorem Ratio.scale (q : 0 < r) (a : 0 < s) (b : 0 < t) : 𝓣.Ratio 𝒰 W s t K → 𝓣.Ratio 𝒰 W (r * s) (r * t) K
  | ⟨Z, z, h⟩ => ⟨_, z.along q, by simpa only [map_mul, φ.along_along q a, φ.along_along q b] using h.along (φ := φ) q⟩

namespace IsRuler
variable [Complete Ω] (w : 𝓣.IsRuler 𝒰 W)
include w

theorem le (p : 0 < s) (l : s ≤ t) : 𝓣.LeUpToNegligible 𝒰 (φ.along s W) (φ.along t W) := by
  obtain rfl | l := l.eq_or_lt
  · exact .refl _
  have q := sub_pos.2 l
  simpa using (LeUpToNegligible.of_under (.self_mul w.rich (w.systems.along p) (w.systems.along q))).trans (w.add p q)

theorem ratio_one (p : 0 < t) (l : t ≤ s) : 𝓣.Ratio 𝒰 W s t 1 :=
  have := p.trans_le l
  (w.le p l).imp fun _ ⟨z, u⟩ => ⟨z, .of_under u⟩

theorem exists_ratio (p : 0 < s) (q : 0 < t) : ∃ K ≥ 1, 𝓣.Ratio 𝒰 W s t K := by
  obtain ⟨B, R, b, size, Z, z, u⟩ := w.double
  have two : 𝓣.Ratio 𝒰 W 1 2 (max R 1) := ⟨Z, z, fun C κ v c p f => by
    refine HasFewFunctionsInMean.under (M := Z * W * C * B) (fun Λ (l : 0 ≤ Λ) => ?_) ((u.mul_right c).congr rfl (by ac_rfl)) p
    have := hullIn_mul_le_of_size (X := Z * W * C) (c := max R 1) (Λ := Λ / max R 1) (by by_systems) p w.rich b (by positivity)
      (size.mono fun n h => h.trans (mul_le_mul_of_nonneg_right (by simp) (Sys.rank_nonneg _))) (by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    rw [φ.along_one] at f
    grw [this, f _ (by positivity)]⟩
  have pow (m : ℕ) : 𝓣.Ratio 𝒰 W s (s * 2 ^ m) (max R 1 ^ m) := by
    induction m with
    | zero => simpa using w.ratio_one p le_rfl
    | succ m ih => rw [pow_succ, pow_succ', ← mul_assoc]; exact ih.trans (by simpa using two.scale (r := s * 2 ^ m) (by positivity) one_pos two_pos)
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt (t / s) one_lt_two
  exact ⟨_, by simpa using one_le_pow₀ (le_max_right R 1), (pow m).trans (w.ratio_one q ((div_le_iff₀' p).1 l.le))⟩

variable [Unbounded (𝒰 : Filter I)]

theorem exists_universal : ∃ U, 𝓣.Negligible 𝒰 U ∧ ∀ {s t K}, 0 < s → 𝓣.Ratio 𝒰 W s t K → MeanMultiplicityLeCost k 𝒰 (φ.along t W) (U * φ.along s W) K := by
  obtain ⟨U, u, h⟩ := exists_all (𝓣 := 𝓣) (𝒰 := 𝒰) w.rich
    (p := fun (a : {a : ℚ × ℚ × ℚ // 0 < a.1 ∧ 𝓣.Ratio 𝒰 W a.1 a.2.1 a.2.2}) U => MeanMultiplicityLeCost k 𝒰 (φ.along a.1.2.1 W) (U * φ.along a.1.1 W) a.1.2.2)
    fun ⟨a, p, Z, z, h⟩ => ⟨Z, z, fun P o u => by simpa using h.trans (.of_under (u.mul_right (w.systems.along (φ := φ) p)))⟩
  refine ⟨U, u, fun {s t K} p r C κ v c q f Λ l => ?_⟩
  by_contra! lt
  obtain ⟨y, m, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := (· * v)) (x₀ := K) (by fun_prop) continuousAt_const lt))
  obtain ⟨x, i⟩ := exists_rat_btwn (show K < y from m)
  exact (h ⟨(s, t, x), p, r.mono i.1.le⟩ C κ v c q f Λ l).not_gt (sub i)

theorem exists_uniform (z : 𝓣.Negligible 𝒰 Z) : ∃ T B, 𝓣.Bounded 𝒰 T ∧ Systems k 𝒰 T ∧ ∀ y > 0, ∃ κ : I → ℝ, (∀ n, 0 < κ n) ∧
    HasFewFunctionsInMean k 𝒰 (T * φ.along y (Z * W)) κ B ∧ 3 / 16 ≤ hullIn k 𝒰 (T * φ.along y W) κ 1 := by
  have r := w.rich
  obtain ⟨U, u, univ⟩ := w.exists_universal
  choose P neg quot using fun x : {x : ℚ // 0 < x} => w.quotient .one x.2
  obtain ⟨Q, q, above⟩ := exists_above r neg
  obtain ⟨Y, y, flows⟩ := exists_above r fun x : {x : ℚ // 0 < x} => z.along x.2
  obtain ⟨P₁, p₁, first⟩ := w.quotient ((u.mul q).mul y) one_pos
  obtain ⟨R, μ, b, o, p, rich, ⟨C, C0, few⟩, t, t0, A, A0, P₂, p₂, inside⟩ := w.ray p₁
  obtain ⟨T, bT, oT, fT, near⟩ := first R (C * μ ·) (1 / 16) b o (fun n => mul_pos C0 (p n)) (by norm_num) <| by
    rw [mul_one, hullIn_unit (by by_systems) p C0 zero_le_one, mul_one, div_lt_iff₀ C0]; linarith
  rw [negligible_unit_of_finite_mean C0 p] at fT
  have upper {x K} (h : 𝓣.Ratio 𝒰 W 1 x K) : HasFewFunctionsInMean k 𝒰 (T * (Q * φ.along x W) * Y) μ (K * (C * 1)) :=
    (univ one_pos h (T * Q * Y) μ _ (by by_systems) p (fT.congr (by ac_rfl))).congr (by ac_rfl)
  obtain ⟨K₀, -, start⟩ := w.exists_ratio one_pos (mul_pos two_pos t0)
  refine ⟨T * Q, 64 * A * K₀ * C, bT.mul q.bounded, by by_systems, fun x x0 => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
  have pos : 0 < x := by linarith
  have lower Λ l := (near (Q * φ.along (2 * x) W) μ (by by_systems) p Λ l).1
  obtain ⟨Λ, l, lo, hi⟩ : ∃ Λ > 0, Λ / 4 ≤ hullIn k 𝒰 (R * (Q * φ.along (2 * x) W)) μ Λ ∧ hullIn k 𝒰 (R * (Q * φ.along (2 * x) W)) μ (2 * Λ) < 2 * Λ / 4 := by
    by_contra! h
    have all (j : ℕ) : 2 ^ j / 4 ≤ hullIn k 𝒰 (R * (Q * φ.along (2 * x) W)) μ (2 ^ j) := by
      induction j with
      | zero => rw [pow_zero]; linarith [hullIn_le_mul (Y := Q * φ.along (2 * x) W) o p r (by by_systems) zero_le_one]
      | succ j ih => rw [pow_succ']; exact h _ (by positivity) ih
    obtain ⟨K, -, ratio⟩ := w.exists_ratio one_pos x0
    obtain ⟨j, big⟩ := pow_unbounded_of_one_lt (16 / 3 * (K * C)) one_lt_two
    linarith [all j, lower (2 ^ j) (by positivity), show _ ≤ _ from (HasFewFunctionsInMean.left (upper ratio) r p (by by_systems) y.systems) (2 ^ j) (by positivity)]
  have l2 := mul_pos two_pos l
  have := neg ⟨x, pos⟩
  obtain ⟨S, -, oS, fS, close⟩ := quot ⟨x, pos⟩ R (2 * Λ * μ ·) (1 / 4) b o (fun n => mul_pos l2 (p n)) le_rfl <| by
    dsimp only
    rw [hullIn_unit (by by_systems) p l2 zero_le_one, mul_one, div_lt_iff₀ l2]
    linarith [(((above ⟨x, pos⟩).mul_right (w.systems.along (φ := φ) x0)).mul_left o).hullIn_le (by by_systems) (by by_systems) p l2.le]
  dsimp only at fS
  rw [one_mul, negligible_unit_of_finite_mean l2 p] at fS
  have ratio : 𝓣.Ratio 𝒰 W t x (64 * A * Λ) := ⟨P₂, p₂, fun M κ v m p' f => by
    have small : HasFewFunctionsInMean k 𝒰 (S * M) κ (2 * (A * v)) := fun L z => by grw [(close M κ m p' L z).2, inside M κ m p' L z, f L z]
    refine (fS.petridis (K := 8 * Λ) (c := 1 / 4) r p p' (by positivity) one_pos (by norm_num) ?_ fun X s => small.part (by norm_num) s p').mono (by linarith)
    have := (close 1 μ .one p 1 zero_le_one).1
    simp only [mul_one] at this
    linarith [show 2 * Λ * 1 / (8 * Λ) = 1 / 4 by field_simp; norm_num]⟩
  refine ⟨(Λ * μ ·), fun n => mul_pos l (p n), ?_, ?_⟩
  · rw [map_mul, negligible_unit_of_finite_mean l p]
    refine (((upper (start.trans (ratio.scale two_pos t0 pos))).under (N := _ * φ.along (2 * x) Z) ((flows ⟨_, x0⟩).mul_left (by by_systems)) p).congr
      (by generalize 2 * x = x; ac_rfl)).mono (by linarith)
  · rw [hullIn_unit (by by_systems) p l zero_le_one, mul_one, le_div_iff₀ l, mul_assoc]
    linarith [lower Λ l.le]

theorem exists_finite (z : 𝓣.Negligible 𝒰 Z) : ∃ S κ v, 𝓣.Negligible 𝒰 S ∧ (∀ n, 0 < κ n) ∧ HasFewFunctionsInMean k 𝒰 (S * (Z * W)) κ v ∧ 0 < hullIn k 𝒰 (S * W) κ 1 := by
  obtain ⟨T, B, b, o, h⟩ := w.exists_uniform z
  choose! μ p few lo using h
  have le := Ultrafilter.of_le (𝓝[>] (0 : ℚ))
  have pos : ∀ᶠ t : ℚ in Ultrafilter.of (𝓝[>] (0 : ℚ)), 0 < t := le self_mem_nhdsWithin
  obtain ⟨S, κ, s, q, lim⟩ := exists_limit (𝓣 := 𝓣) (𝒰 := 𝒰) (S := (φ.along · T)) (μ := (μ ·⁻¹)) (s := {Z * W, W}) _
    (fun δ d => Eventually.and (le (b δ d)) (pos.mono fun t z => p _ (inv_pos.2 z))) (by simp)
  refine ⟨S, κ, B, s, q, fun Λ l => le_of_tendsto (lim _ (by simp) (by by_systems) Λ l) (pos.mono fun t z => ?_),
    lt_of_lt_of_le (b := 3 / 16) (by norm_num) (ge_of_tendsto (lim _ (by simp) w.systems 1 zero_le_one) (pos.mono fun t z => ?_))⟩ <;> rw [φ.hullIn_along_mul z]
  exacts [few _ (inv_pos.2 z) Λ l, lo _ (inv_pos.2 z)]

theorem exists_absorbing (z : 𝓣.Negligible 𝒰 Z) : ∃ S κ v, 𝓣.Negligible 𝒰 S ∧ (∀ n, 0 < κ n) ∧ HasFewFunctionsInMean k 𝒰 (S * W) κ v ∧ 0 < hullIn k 𝒰 (S * W) κ 1 ∧
    ∀ t > 0, ∀ Λ ≥ 0, hullIn k 𝒰 (S * (Z * φ.along t W)) κ Λ = hullIn k 𝒰 (S * φ.along t W) κ Λ := by
  obtain ⟨Y, y, above⟩ := exists_above w.rich z.pow
  obtain ⟨T, μ, v, neg, p, few, lo⟩ := w.exists_finite y
  obtain ⟨S, κ, s, q, lim⟩ := exists_limit (𝓣 := 𝓣) (𝒰 := 𝒰) (S := (T * Z ^ ·)) (μ := fun _ => μ) (hyperfilter ℕ)
    (fun δ d => .of_forall fun j => ⟨neg.mul (z.pow j) δ d, p⟩) ((Set.countable_range (φ.along · W)).union (Set.countable_range (Z * φ.along · W)))
  have one := lim W (.inl ⟨1, by simp⟩) w.systems
  have mono {N Λ} (x : Systems k 𝒰 N) (l : 0 ≤ Λ) : Monotone fun j : ℕ => hullIn k 𝒰 (T * Z ^ j * N) μ Λ := monotone_nat_of_le_succ fun j => by
    rw [pow_succ, ← mul_assoc, mul_right_comm _ Z]; exact hullIn_le_mul (by by_systems) p w.rich z.systems l
  refine ⟨S, κ, v, s, q, fun Λ l => le_of_tendsto' (one Λ l) fun j => ?_,
    lo.trans_le (ge_of_tendsto' (one 1 zero_le_one) fun j => by simpa using mono w.systems zero_le_one j.zero_le), fun t t0 Λ l => ?_⟩
  · rw [mul_assoc]; exact few.under (((above j).mul_right w.systems).mul_left neg.systems) p (by by_systems) (by by_systems) Λ l
  have x := w.systems.along (φ := φ) t0
  have sup := tendsto_atTop_ciSup (mono x l) ⟨Λ, Set.forall_mem_range.2 fun j => hullIn_le (by by_systems) p l⟩
  rw [tendsto_nhds_unique (lim _ (.inl ⟨t, rfl⟩) x Λ l) (sup.mono_left Nat.hyperfilter_le_atTop)]
  refine tendsto_nhds_unique (lim _ (.inr ⟨t, rfl⟩) (z.systems.mul x) Λ l) (((sup.comp (tendsto_add_atTop_nat 1)).mono_left Nat.hyperfilter_le_atTop).congr fun j => ?_)
  simp [pow_succ, mul_assoc]

end IsRuler
end Smallness
end FormsAsCovers.Powers
