import Gln.GaussianModel.FiniteCovers.GenericPrime.Fit.Defs
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

noncomputable section
namespace FiniteCoverTheory.Generic
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives MeasureTheory Set Filter Real
open Integers (placesOver PrimePlace locDist)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {S S' : Finset Nat.Primes} {Δ ε ε' c : ℝ}
  {f g : PrimePlace L → ℝ} {y z : L.SubspaceFlag}

theorem log_div_pos (q : Nat.Primes) : 0 < log q / q := div_pos (log_pos (mod_cast q.2.one_lt)) (mod_cast q.2.pos)

theorem weight_pos (n : S.Nonempty) : 0 < weight S := Finset.sum_pos (fun q _ => log_div_pos q) n

variable (P) in
theorem ae_order (p : 0 < Δ) (q) : ∀ᵐ v ∂placesOver P.D q, RegularPlace v ∧ 0 < order P Δ (q, v) :=
  (ae_liesOver P.D q).mono fun _ o => ⟨o.regular, mul_pos (mul_pos p (log_div_pos q)) o.pos⟩

namespace MeanLE

theorem mono (h : MeanLE P S ε f) (l : ε ≤ ε') (k : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, g (q, v) ≤ f (q, v)) : MeanLE P S ε' g :=
  let ⟨δ, i, a, s⟩ := h
  ⟨δ, i, fun q m => EventuallyLE.trans (k q m) (a q m),
    s.trans (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun q _ => (log_div_pos q).le))⟩

theorem mono' (h : MeanLE P S ε f) (p : 0 < Δ) (l : ε ≤ ε') (k : ∀ ω, RegularPlace ω.2 → 0 < order P Δ ω → g ω ≤ f ω) : MeanLE P S ε' g :=
  h.mono l fun q _ => (ae_order P p q).mono fun _ r => k _ r.1 r.2

theorem weaken (h : MeanLE P S ε f) (l : ε ≤ ε') : MeanLE P S ε' f := h.mono l (by simp)

theorem const (c : ℝ) : MeanLE P S c fun _ => c :=
  ⟨fun _ _ => c, fun _ _ => integrable_const c, by simp, by simp [weight, Finset.mul_sum, mul_comm]⟩

theorem add (h : MeanLE P S ε f) (k : MeanLE P S ε' g) : MeanLE P S (ε + ε') fun ω => f ω + g ω := by
  obtain ⟨δ, i, a, s⟩ := h
  obtain ⟨δ', i', a', s'⟩ := k
  refine ⟨fun q v => δ q v + δ' q v, fun q m => (i q m).add (i' q m), fun q m => ((a q m).and (a' q m)).mono fun _ l => add_le_add l.1 l.2, ?_⟩
  rw [Finset.sum_congr rfl fun q m => by rw [integral_add (i q m) (i' q m), mul_add], Finset.sum_add_distrib]; linarith

theorem sum {ι : Type*} {s : Finset ι} {f : ι → PrimePlace L → ℝ} (h : ∀ i ∈ s, MeanLE P S ε (f i)) :
    MeanLE P S (s.card * ε) fun ω => ∑ i ∈ s, f i ω := by
  induction s using Finset.cons_induction with
  | empty => simpa using const 0
  | cons a s _ k =>
    simp only [Finset.sum_cons, Finset.card_cons]
    exact ((h a (by simp)).add (k fun i m => h i (by simp [m]))).weaken (by push_cast; linarith)

theorem const_mul (h : MeanLE P S ε f) (p : 0 ≤ c) : MeanLE P S (c * ε) fun ω => c * f ω := by
  obtain ⟨δ, i, a, s⟩ := h
  refine ⟨fun q v => c * δ q v, fun q m => (i q m).const_mul c, fun q m => (a q m).mono fun _ l => mul_le_mul_of_nonneg_left l p, ?_⟩
  simp only [integral_const_mul, mul_left_comm _ c, ← Finset.mul_sum, mul_assoc]; gcongr

theorem le (h : MeanLE P S ε f) (n : S.Nonempty) (k : ∀ q ∈ S, ∀ᵐ v ∂placesOver P.D q, c ≤ f (q, v)) : c ≤ ε := by
  obtain ⟨δ, i, a, s⟩ := h.mono (g := fun _ => c) le_rfl k
  refine le_of_mul_le_mul_right (le_trans ?_ s) (weight_pos n)
  rw [mul_comm, weight, Finset.sum_mul]
  exact Finset.sum_le_sum fun q m => mul_le_mul_of_nonneg_left (by simpa using integral_mono_ae (integrable_const c) (i q m) (a q m)) (log_div_pos q).le

theorem restrict (h : MeanLE P S ε f) (p : ∀ ω, 0 ≤ f ω) (l : S' ⊆ S) (n : S'.Nonempty) : MeanLE P S' (ε * weight S / weight S') f := by
  obtain ⟨δ, i, a, s⟩ := h
  refine ⟨δ, fun q m => i q (l m), fun q m => a q (l m), ?_⟩
  rw [div_mul_cancel₀ _ (weight_pos n).ne']
  exact (Finset.sum_le_sum_of_subset_of_nonneg l fun q m _ =>
    mul_nonneg (log_div_pos q).le (integral_nonneg_of_ae ((a q m).mono fun _ => (p _).trans))).trans s

theorem cost_meanLE_of_liouville {f : L.Place → ℝ → ℝ} (h : HasTotalLengthLeCost (ε * Δ * weight S) f) (p : 0 < Δ) : MeanLE P S ε fun ω => f ω.2 (order P Δ ω) := by
  obtain ⟨δ, i, -, s, a⟩ := h.exists_loss P.D
  have d (q) := mul_pos p (log_div_pos q)
  refine ⟨fun q v => δ q v / (Δ * (log q / q)), fun q _ => (i q).div_const _, fun q _ => (a q).mono fun v l => (le_div_iff₀' (d q)).2 (l _ (d q)), ?_⟩
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ ((s S).trans_eq (mul_right_comm ..))) p
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_div, mul_right_comm, mul_comm _ Δ, mul_div_cancel₀ _ (d q).ne']

end MeanLE

theorem dist_add_add_le' {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (y z y' z' : GaussianFoundations.Flag α) :
    dist (y + z) (y' + z') ≤ dist y y' + dist z z' :=
  (dist_triangle _ (y' + z) _).trans (add_le_add (dist_add_le ..) (by simpa only [add_comm y'] using dist_add_le z z' y'))

variable (P) (n : S.Nonempty) (p : 0 < Δ) (fy : y.height ≠ ⊤) (fz : z.height ≠ ⊤)
include n p fy fz

theorem meanLE_loss : MeanLE P S (2 * (y.height.toReal + z.height.toReal - (y ⊓ z).height.toReal - (y ⊔ z).height.toReal) / (Δ * weight S))
    fun ω => dist y z - flagDist ω.2 (order P Δ ω) y z := by
  have m (q) : Measurable fun v => order P Δ (q, v) := (Places.measurable_order (P.D.div q)).const_mul (Δ * (log q / q))
  have i (q) : Integrable (fun v => flagDist v (order P Δ (q, v)) y z) (placesOver P.D q) := integrable_flagDist y z measurable_id (m q)
  refine ⟨fun q v => dist y z - flagDist v (order P Δ (q, v)) y z, fun q _ => (integrable_const _).sub (i q), by simp, ?_⟩
  have I := Integrates.sum S fun q => ((integrates_dist y z).sub (integrates_swap (P := placesOver P.D q) (f := fun _ => 1)
    (X := fun v => flagDist v (order P Δ (q, v)) y z) (k := fun v t => locDist v (order P Δ (q, v)) (y t) (z t))
    (measurable_locDist_step y z measurable_fst ((m q).comp measurable_fst) measurable_snd) measurable_const (fun _ _ => Integers.locDist_nonneg ..)
    (fun _ => ⟨integrable_locDist_step .., rfl⟩) (by simpa using i q))).mul (Δ * (log q / q))
  have fin := ENNReal.add_ne_top.2 ⟨fy, fz⟩
  have J := ((((integrates_ht fy).add (integrates_ht fz)).sub (integrates_ht (ne_top_of_le_ne_top fin (height_inf_le y z)))).sub
    (integrates_ht (ne_top_of_le_ne_top fin (height_sup_le y z)))).mul 2
  have := integral_mono_ae I.1 J.1 (by
    filter_upwards [ae_finiteHeight fy, ae_finiteHeight fz] with t a b
    have c := ((cost_lengthBound_sup a b).const_mul zero_le_two).mono (g := fun v a => dist (y t) (z t) - locDist v a (y t) (z t)) le_rfl
      fun v r a p => (r.locLoss_eq p _ _).le
    refine le_of_eq_of_le (Finset.sum_congr rfl fun q _ => ?_) (c.sum_integral_le P.D (S := S) fun q _ => (mul_pos p (log_div_pos q)).le)
    rw [integral_sub (integrable_const _)]
    · simp [order]
    · exact .of_bound (measurable_locDist_step y z measurable_id (m q) measurable_const).aestronglyMeasurable (dist (y t) (z t))
        (.of_forall fun v => (norm_of_nonneg (Integers.locDist_nonneg ..)).trans_le (Integers.locDist_le ..)))
  rw [I.2, J.2] at this
  rw [← div_div, div_mul_cancel₀ _ (weight_pos n).ne', le_div_iff₀' p, Finset.mul_sum]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun q _ => ?_) this
  rw [integral_sub (integrable_const _) (i q)]; simp [mul_assoc]

theorem meanLE_add (l : 2 * (y.height.toReal + z.height.toReal) / (Δ * weight S) < ε) : MeanLE P S ε fun ω =>
    dist ((y + z).map (redMap ω.2 (order P Δ ω))) (y.map (redMap ω.2 (order P Δ ω)) + z.map (redMap ω.2 (order P Δ ω))) := by
  let r (ω : PrimePlace L) := redMap ω.2 (order P Δ ω)
  have s (ω) : (r ω).IsSpec := isSpec_redMap ..
  obtain ⟨a, b, ⟨e, -, -, h⟩, d⟩ := exists_fold (y := y) (z := z) (p := fun a b => a + b = y + z ∧ a.height ≠ ⊤ ∧ b.height ≠ ⊤ ∧
    MeanLE P S (2 * (y.height.toReal + z.height.toReal - a.height.toReal - b.height.toReal) / (Δ * weight S))
      fun ω => dist (a.map (r ω) + b.map (r ω)) (y.map (r ω) + z.map (r ω))) (by
    rintro a b c ⟨e, fa, fb, h⟩
    have fin := ENNReal.add_ne_top.2 ⟨fa, fb⟩
    simp only [map_shift, shift_add, add_shift, shift_shift, add_neg_cancel, neg_add_cancel, shift_zero, height_shift, Flag.inf_add_sup]
    refine ⟨e, ne_top_of_le_ne_top fin (height_inf_le a b), ne_top_of_le_ne_top fin (height_sup_le a b),
      ((meanLE_loss P n p fa fb).add h).mono' p (le_of_eq (by ring)) fun ω g o => ?_⟩
    refine (dist_triangle _ (a.map (r ω) + b.map (r ω)) _).trans (add_le_add ?_ le_rfl)
    rw [← Flag.inf_add_sup (a.map _), g.flagDist_eq o]
    refine (dist_add_add_le' ..).trans ?_
    have u := congrArg mean (Flag.inf_add_sup a b)
    have v := congrArg mean (Flag.inf_add_sup (a.map (r ω)) (b.map (r ω)))
    change _ ≤ _ - dist (a.map (r ω)) (b.map (r ω))
    rw [Flag.dist_of_le (y := (a ⊓ b).map (r ω)) fun _ => (r ω).inf_le .., dist_comm,
      Flag.dist_of_le (z := (a ⊔ b).map (r ω)) fun _ => (r ω).le_sup .., dist_eq_inf, dist_eq_inf]
    simp only [mean_add, (s ω).mean] at u v ⊢; linarith) ⟨rfl, fy, fz, by simpa using MeanLE.const 0⟩ (half_pos (sub_pos.2 l))
  refine (h.add (.const (2 * dist a b))).mono' p ?_ fun ω _ _ => ?_
  · have := weight_pos n
    have : 2 * (y.height.toReal + z.height.toReal - a.height.toReal - b.height.toReal) / (Δ * weight S) ≤
      2 * (y.height.toReal + z.height.toReal - 0 - 0) / (Δ * weight S) := by gcongr <;> simp
    simp only [sub_zero] at this; linarith
  · have u := ((s ω).dist_le _ _).trans (dist_add_le a b b)
    have v := (dist_add_le _ _ (b.map (r ω))).trans ((s ω).dist_le b a)
    rw [e, Flag.add_self, Flag.map_smul, ← Flag.add_self] at u
    refine (dist_triangle4 _ (b.map (r ω) + b.map (r ω)) (a.map (r ω) + b.map (r ω)) _).trans ?_
    linarith [dist_comm a b]

end FiniteCoverTheory.Generic
