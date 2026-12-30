import Gln.GaussianModel.FiniteCovers.Probes.Zeros.ProbeZeros

noncomputable section
namespace FiniteCoverTheory.Probes.Zeros
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

section

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {a b : ℝ} {z : GaussianFoundations.Flag α}

theorem integral_meanOn (s : z.LawSupportedIn (Icc a b)) (l : a ≤ 0) (k : 0 ≤ b) (y : GaussianFoundations.Flag α) :
    ∫ t in a..b, (y.meanOn (z t) - y.mean) = pair y z - b * y.mean := by
  obtain ⟨lo, hi⟩ := lawSupportedIn_Icc_iff.1 s
  have i : Integrates ((Ioc 0 b).indicator fun _ => y.mean) (b * y.mean) :=
    ⟨(integrable_indicator_iff measurableSet_Ioc).2 (by simp), by simp [k]⟩
  rw [intervalIntegral.integral_of_le (l.trans k)]
  refine (((integrates_pair y z).sub i).on measurableSet_Ioc fun t => ?_).2
  obtain c | c := le_or_gt t a
  · simp [top_unique (lo ▸ z.antitone c), c.trans l, c.not_gt, (c.trans l).not_gt]
  obtain d | d := lt_or_ge b t
  · simp [hi t d, d.not_ge, (k.trans_lt d).not_ge]
  obtain e | e := le_or_gt t 0
  · simp [c, d, e, e.not_gt]
  · simp [c, d, e, e.not_ge]

theorem integral_corank_sup (s : z.LawSupportedIn (Icc a b)) (l : a ≤ 0) (k : 0 ≤ b) (Y : α) :
    ∫ t in a..b, cork (z t ⊔ Y) = z.meanOn Y - z.mean + b * cork Y := by
  have i (Y : α) : IntervalIntegrable (fun t => rk (Y ⊓ z t) - rk Y) volume a b := Antitone.intervalIntegrable fun _ _ _ => by gcongr
  have j (Y : α) : ∫ t in a..b, (rk (Y ⊓ z t) - rk Y) = z.meanOn Y - b * rk Y := by simpa [Flag.pair_comm _ z] using integral_meanOn s l k (ind Y)
  have := intervalIntegral.integral_sub (i Y) (i ⊤)
  rw [j, j, meanOn_top] at this
  refine Eq.trans ?_ (this.trans (by rw [cork]; ring))
  congr with t; rw [cork, top_inf_eq, inf_comm]; linarith [rk_sup_add_inf (z t) Y]

theorem monotone_corank_sup (z : GaussianFoundations.Flag α) (Y : α) : Monotone fun t => cork (z t ⊔ Y) := fun _ _ l => jetCorank_anti (sup_le_sup_right (z.antitone l) Y)

theorem antitone_meanOn (s : z.LawSupportedIn (Icc a 0)) (l : a ≤ 0) : Antitone z.meanOn := fun X Y k => by
  have := intervalIntegral.integral_mono (μ := volume) l (monotone_corank_sup z Y).intervalIntegrable (monotone_corank_sup z X).intervalIntegrable fun t =>
    jetCorank_anti (sup_le_sup_left k _)
  simpa [integral_corank_sup s l le_rfl] using this

theorem meanOn_sub_le (y z : GaussianFoundations.Flag α) (Y : α) : y.meanOn Y - z.meanOn Y ≤ dist y z :=
  ((integrates_meanOn y Y).sub (integrates_meanOn z Y)).le (integrates_dist y z) fun t => by
    linarith [le_of_abs_le (abs_rk_sub_le (y t ⊓ Y) (z t ⊓ Y)), dist_inf_inf (y t) Y (z t) Y, dist_self Y]

theorem corank_mul_corank {K : α} (Y : Jets K) : cork K * cork Y = cork Y.1 := by
  rw [cork.eq_1 Y, mul_sub, Jets.corank_mul_rank, Jets.corank_mul_rank, cork]; simp

end

variable {L : Lin} [World L] [Sheaves L] [Places L]

def Upper (D : PrimeDivisors L Nat.Primes) (T : Finset Nat.Primes) (F : Nat.Primes → L.Place → ℝ) (c : ℝ) : Prop :=
  ∃ δ : Nat.Primes → L.Place → ℝ, (∀ p ∈ T, Integrable (δ p) (placesOver D p) ∧ ∀ᵐ v ∂placesOver D p, F p v ≤ δ p v) ∧
    ∑ p ∈ T, log p / p * ∫ v, δ p v ∂placesOver D p ≤ c

theorem weight_pos (p : Nat.Primes) : 0 < log p / p := div_pos (log_pos p) (mod_cast p.2.pos)

namespace Upper

variable {D : PrimeDivisors L Nat.Primes} {T : Finset Nat.Primes} {F G : Nat.Primes → L.Place → ℝ} {a b c : ℝ}

theorem mono (h : Upper D T F a) (l : a ≤ b) (k : ∀ p ∈ T, ∀ᵐ v ∂placesOver D p, G p v ≤ F p v) : Upper D T G b :=
  let ⟨δ, i, s⟩ := h; ⟨δ, fun p m => ⟨(i p m).1, EventuallyLE.trans (k p m) (i p m).2⟩, s.trans l⟩

theorem of_le (h : Upper D T F a) (l : a ≤ b) (k : ∀ p ∈ T, ∀ v, G p v ≤ F p v) : Upper D T G b := h.mono l fun p m => .of_forall (k p m)

theorem const (D : PrimeDivisors L Nat.Primes) (T) (f : Nat.Primes → ℝ) : Upper D T (fun p _ => f p) (∑ p ∈ T, log p / p * f p) :=
  ⟨fun p _ => f p, by simp, by simp⟩

theorem add : Upper D T F a → Upper D T G b → Upper D T (fun p v => F p v + G p v) (a + b)
  | ⟨δ, i, s⟩, ⟨ε, j, t⟩ => by
    refine ⟨fun p v => δ p v + ε p v, fun p m => ⟨(i p m).1.add (j p m).1, EventuallyLE.add_le_add (i p m).2 (j p m).2⟩, le_trans ?_ (add_le_add s t)⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p m => by rw [integral_add (i p m).1 (j p m).1, mul_add]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → Nat.Primes → L.Place → ℝ} {c : ι → ℝ} (h : ∀ i ∈ s, Upper D T (F i) (c i)) :
    Upper D T (fun p v => ∑ i ∈ s, F i p v) (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const D T 0
  | cons i s n k => rw [Finset.forall_mem_cons] at h; simpa using h.1.add (k h.2)

theorem extend {T'} (h : Upper D T F a) (l : T ⊆ T') (k : ∀ p ∈ T', p ∉ T → ∀ᵐ v ∂placesOver D p, F p v ≤ 0) : Upper D T' F a := by
  obtain ⟨δ, i, s⟩ := h
  refine ⟨fun p v => if p ∈ T then δ p v else 0, fun p m => ?_, (Finset.sum_subset_zero_on_sdiff l (by simp +contextual) (by simp +contextual)).ge.trans s⟩
  by_cases n : p ∈ T
  exacts [by simpa [n] using i p n, by simpa [n] using k p m n]

theorem mul (h : Upper D T F a) (n : 0 ≤ c) : Upper D T (fun p v => c * F p v) (c * a) := by
  obtain ⟨δ, i, s⟩ := h
  refine ⟨fun p v => c * δ p v, fun p m => ⟨(i p m).1.const_mul c, (i p m).2.mono fun _ l => mul_le_mul_of_nonneg_left l n⟩, ?_⟩
  simpa only [integral_const_mul, Finset.mul_sum, mul_left_comm c] using mul_le_mul_of_nonneg_left s n

theorem sum_le (h : Upper D T F a) (k : ∀ p ∈ T, Integrable (F p) (placesOver D p)) : ∑ p ∈ T, log p / p * ∫ v, F p v ∂placesOver D p ≤ a :=
  let ⟨_, i, s⟩ := h
  (Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (integral_mono_ae (k p m) (i p m).1 (i p m).2) (weight_pos p).le).trans s

theorem nonneg (h : Upper D T F a) (k : ∀ p ∈ T, ∀ᵐ v ∂placesOver D p, 0 ≤ F p v) : 0 ≤ a := by simpa using (h.mono le_rfl k).sum_le (by simp)

theorem exceptions (D : PrimeDivisors L Nat.Primes) (T E : Finset Nat.Primes) : Upper D T (fun p _ => if p ∈ E then 1 else 0) (∑ p ∈ E, log p / p) :=
  (const D T _).of_le (by simpa using Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁ := T)) fun p _ _ => (weight_pos p).le) fun _ _ _ => le_rfl

theorem cost_liouville_inequality_one_more_prime {f : L.Place → ℝ → ℝ} {H Δ : ℝ} {q} {d : Nat.Primes → ℝ} (h : HasTotalLengthLeCost H f) (n : q ∉ T) (d0 : ∀ p, 0 ≤ d p) (c0 : 0 ≤ c)
    (l : 0 < Δ → ∀ᵐ v ∂placesOver D q, c ≤ f v (Δ * D.ord q v)) :
    Upper D T (fun p v => d p * f v (d p * (log p / p) * D.ord p v)) (H - Δ * c) := by
  obtain ⟨δ, i, z, s, k⟩ := h.exists_loss D
  refine ⟨fun p v => δ p v / (log p / p), fun p _ => ⟨(i p).div_const _, ?_⟩, ?_⟩
  · filter_upwards [z p, k p] with v z k
    rw [le_div_iff₀ (weight_pos p), mul_right_comm]
    obtain e | e := (d0 p).eq_or_lt
    exacts [by simpa [← e] using z, k _ (mul_pos e (weight_pos p))]
  have : Δ * c ≤ ∫ v, δ q v ∂placesOver D q := by
    obtain e | e := le_or_gt Δ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg e c0).trans (integral_nonneg_of_ae (z q))
    refine le_trans (by simp) (integral_mono_ae (integrable_const (Δ * c)) (i q) ?_)
    filter_upwards [l e, k q] with v l k using (mul_le_mul_of_nonneg_left l e.le).trans (k Δ e)
  simp only [integral_div, mul_div_cancel₀ _ (weight_pos _).ne']
  linarith [(Finset.sum_cons n).ge.trans (s (T.cons q n))]

theorem integral {F : ℝ → Nat.Primes → L.Place → ℝ} {G : ℝ → ℝ} {ε : ℝ} (h : ∀ t, Upper D T (F t) (G t)) (f : ∀ p ∈ T, ∀ v, Monotone (F · p v))
    (g : Monotone G) (l : a ≤ b) (e : 0 < ε) : Upper D T (fun p v => ∫ t in a..b, F t p v) ((∫ t in a..b, G t) + ε) := by
  have key {m : ℝ} (m0 : 0 ≤ m) (n : ℕ) : Upper D T (fun p v => ∫ t in a..a + n * m, F t p v) (∫ t in a + m..a + n * m + m, G t) := by
    induction n with
    | zero => simpa using const D T 0
    | succ n i =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      generalize a + n * m = x at *
      refine (i.add ((h (x + m)).mul m0)).of_le ?_ fun p k v => ?_
      · rw [← intervalIntegral.integral_add_adjacent_intervals (b := x + m) (c := x + m + m) g.intervalIntegrable g.intervalIntegrable]
        simpa using intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right m0) (intervalIntegrable_const (c := G (x + m))) g.intervalIntegrable fun _ l => g l.1
      · have f := f p k v
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (c := x + m) f.intervalIntegrable f.intervalIntegrable]
        simpa using intervalIntegral.integral_mono_on (μ := volume) (le_add_of_nonneg_right m0) f.intervalIntegrable (intervalIntegrable_const (c := F (x + m) p v)) fun _ l => f l.2
  have c : Continuous fun m => ∫ t in a + m..b + m, G t := by
    have c := intervalIntegral.continuous_primitive (μ := volume) (fun _ _ => g.intervalIntegrable) 0
    exact ((c.comp (continuous_const_add b)).sub (c.comp (continuous_const_add a))).congr fun m =>
      intervalIntegral.integral_interval_sub_left g.intervalIntegrable g.intervalIntegrable
  obtain ⟨n, k, n0⟩ := ((((c.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (b - a))).eventually_le_const (lt_add_of_pos_right _ e)).and (eventually_ne_atTop 0)).exists
  have := key (div_nonneg (sub_nonneg.2 l) n.cast_nonneg) n
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n0), add_sub_cancel] at this
  exact this.of_le (by simpa using k) fun _ _ _ => le_rfl

end Upper
end FiniteCoverTheory.Probes.Zeros
