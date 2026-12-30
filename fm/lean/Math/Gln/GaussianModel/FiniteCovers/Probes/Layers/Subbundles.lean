import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Probes.Layers.StripHeight
import Gln.GaussianModel.FiniteCovers.Probes.Layers.Flags

noncomputable section
namespace FiniteCoverTheory.Probes.Layers
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w r : ℕ} {a h u x ξ ℓ η Q R : ℝ} {p : Nat.Primes} {v : L.Place}
  {X Y : L.Sub Unit}

def Typical (Q : ℝ) (X Y : L.Sub Unit) (p : Nat.Primes) (v : L.Place) : Prop :=
  ∀ d ≥ Q⁻¹ ^ 3, rk (X ⊔ Y) - rk (redAt v (d * log p * P.D.ord p v) X ⊔ redAt v (d * log p * P.D.ord p v) Y) ≤ Q⁻¹ ^ 4

theorem mostly_typical (q : 0 < Q) (x : Bdl X) (y : Bdl Y) (l : ht X + ht Y ≤ R) : P.Mostly (R * Q ^ 7) (Typical P Q X Y) := by
  rw [show R * Q ^ 7 = R / Q⁻¹ ^ 4 / Q⁻¹ ^ 3 by field_simp]
  exact Plane.Mostly.cost_liouville_inequality_of_depth_ge ((cost_lengthBound_sup x y).le (by linarith [ht_nonneg (Bdl.inf x y), ht_nonneg (Bdl.sup x y)])) (by positivity) (by positivity)

theorem excess_top_sup {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (K X : α) : exc ⊤ (X ⊔ K) = FiniteCoverTheory.cork K * (1 - sh K X) := by
  rw [mul_one_sub, corank_mul_share, excess_top_left₂, excess_eq_corank_sub, sub_sub_cancel]

theorem absorb (q : 4 ≤ Q) (r : 1 ≤ R) (k : ℕ) : 1 ≤ Q ^ k ∧ 2 * R + 2 * Q ^ k ≤ R * Q ^ (k + 1) := by
  have : 1 ≤ Q ^ k := one_le_pow₀ (by linarith)
  exact ⟨this, le_trans (by nlinarith) (show R * (Q ^ k * 4) ≤ R * (Q ^ k * Q) by gcongr)⟩

section
variable (T : ThinStripHypotheses w h u ξ ℓ η Q)
include T

theorem sizes : 4 ≤ Q ∧ 0 < η ∧ 0 < ℓ ∧ 0 < u ∧ 0 < h ∧ 0 < (w : ℝ) ∧ 4 * u ≤ η * h ∧ 4 * (η * h) ≤ h := by
  have q := (exp_pos _).trans_le T.pos; have l := (inv_pos.2 q).trans_le T.length.1; have e := l.trans_le T.length.2
  have pu := (inv_pos.2 q).trans_le T.thin.1; have ph := pos_of_mul_pos_right (pu.trans_le T.thin.2) (sq_nonneg η)
  exact ⟨(inv_le_inv₀ q four_pos).1 (by linarith [T.length.1, T.length.2, T.η_le]), e, l, pu, ph, T.width.1.trans_lt' (by positivity),
    by linear_combination 4 * T.thin.2 + 4 * η * h * T.η_le, by linear_combination 4 * h * T.η_le⟩

theorem fits (l : x < 2 * h) : x * ℓ < w := (mul_lt_mul_of_pos_right l (sizes T).2.2.1).trans_le T.width.1
theorem inv_le_η : Q⁻¹ ≤ η := T.length.1.trans T.length.2

theorem inv_cube_le_mul_div (l : u ≤ x) : Q⁻¹ ^ 3 ≤ x * (ℓ / w) := by
  obtain ⟨q, _, _, _, _, _, -⟩ := sizes T
  grw [← l, T.width.2, ← T.thin.1, ← T.length.1]; field_simp; rfl

theorem le_loss : Q⁻¹ ^ 4 ≤ η * (u * (ℓ / w)) := by
  obtain ⟨q, _, -⟩ := sizes T
  grw [← inv_cube_le_mul_div T le_rfl, ← inv_le_η T, ← pow_succ']

theorem le_depth (l : η * u ≤ x) : Q⁻¹ ^ 3 ≤ x * exp ξ := by
  obtain ⟨q, _, _, _, -⟩ := sizes T
  have : Q⁻¹ ≤ exp ξ := by grw [← T.pos, ← exp_neg, neg_abs_le]
  grw [← l, ← this, ← T.thin.1, ← inv_le_η T, pow_three']

theorem corank_strip (m : x ∈ Icc u h) (ξ) : FiniteCoverTheory.cork (P.K w (strip x ξ ℓ)) = x * (ℓ / w) := by
  obtain ⟨-, -, l, pu, ph, -⟩ := sizes T
  simp [FiniteCoverTheory.cork, rk_strip P (pu.le.trans m.1) l.le (fits T (by linarith [m.2]))]

theorem thin_lt : u < h := by obtain ⟨-, -, -, _, _, -, _, _⟩ := sizes T; linarith

theorem jetCorank_redAt_strip (ξ) : FiniteCoverTheory.cork (redAt v a (P.K w (strip u ξ ℓ))) = u * (ℓ / w) := by
  simpa [FiniteCoverTheory.cork] using corank_strip P T ⟨le_rfl, (thin_lt T).le⟩ ξ

theorem excess_jet_le {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {K : α} (l : u ≤ x) (c : FiniteCoverTheory.cork K = x * (ℓ / w)) (X Y : α) :
    exc (jet K X) (jet K Y) ≤ Q ^ 3 * exc X Y := by
  have := (sizes T).1; have := exc_nonneg X Y; have := FiniteCoverTheory.jetCorank_nonneg K
  grw [Jets.excess_jets_eq_div_corank, val_jet, val_jet, excess_sup_right_le, c, ← inv_cube_le_mul_div T l]; field_simp; rfl

theorem excess_jet_strip_le (X Y : L.Sub Unit) : exc (jet (P.K w (strip h ξ ℓ)) X) (jet _ Y) ≤ Q ^ 3 * dist X Y := by
  have := (sizes T).1
  grw [excess_jet_le T (thin_lt T).le (corank_strip P T ⟨(thin_lt T).le, le_rfl⟩ ξ), excess_le_dist₂]

theorem excess_jet_redAt_strip_le (v a ξ) (X Y : L.Sub Unit) :
    exc (jet (redAt v a (P.K w (strip u ξ ℓ))) (redAt v a Y)) (jet _ (redAt v a X)) ≤ Q ^ 3 * dist X Y := by
  have := (sizes T).1
  grw [excess_jet_le T le_rfl (jetCorank_redAt_strip P T ξ), SlidingFunctions.Cells.excess_redAt_le, excess_le_dist₂, dist_comm]

theorem cube_mul_le (l : x ≤ Q⁻¹ ^ 4) : Q ^ 3 * x ≤ η := by have := (sizes T).1; grw [l, ← inv_le_η T]; field_simp; rfl

omit T in
theorem K_zero : P.K w (strip 0 ξ ℓ) = ⊤ := by rw [show (strip 0 ξ ℓ : Z → ℝ) = 0 by ext; simp [strip_apply], P.K_zero]

variable {P} in
theorem excess_le_sum_layers (ha : a = (1 + η) * u)
    (typ : ∀ i ∈ Finset.range ⌈h / a⌉₊, Typical P Q (X ⊓ P.K w (strip (i * a) ξ ℓ)) (P.K w (strip (i * a + a) ξ ℓ)) p v) :
    letI red := redAt v ((a - u) * exp ξ * log p * P.D.ord p v)
    letI K (x) := P.K w (strip x ξ ℓ)
    exc X (K h) ≤ ∑ i ∈ .range ⌈h / a⌉₊, (exc (red (X ⊓ K (i * a))) (red (K (i * a + a))) + η * (u * (ℓ / w))) := by
  obtain ⟨-, pη, -, pu, ph, -⟩ := sizes T
  have pa : 0 < a := by rw [ha]; positivity
  refine le_trans ?_ ((Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ P.K w (strip (i * a) ξ ℓ))) _).ge.trans (Finset.sum_le_sum fun i m => ?_))
  · rw [Nat.cast_zero, zero_mul, K_zero, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂]
    exact excess_mono₃ le_rfl (strip_anti P ph.le ((div_le_iff₀ pa).1 (Nat.le_ceil _)))
  have k := (typ i m _ (le_depth T (x := a - u) (by linarith))).trans (le_loss T)
  have q := excess_eq_rank_sub_rank_inf₂ (X ⊓ P.K w (strip (i * a) ξ ℓ)) (P.K w (strip (i * a + a) ξ ℓ))
  rw [inf_assoc, inf_of_le_right (strip_anti P (x := i * a) (y := i * a + a) (by positivity) (by linarith)), exc] at q
  rw [Nat.cast_succ, add_one_mul, exc, Spec.rk_eq]; linear_combination k - q

variable {P} in
theorem Good.sh_le (t : Good P p v) (pr : 0 < r) (ha : a = (1 + η) * u)
    (typ : ∀ i ∈ Finset.range ⌈h / a⌉₊, Typical P Q (X ⊓ P.K w (strip (i * a) ξ ℓ)) (P.K w (strip (i * a + a) ξ ℓ)) p v) :
    letI d := (h - u) * exp ξ * log p * P.D.ord p v
    sh (P.K w (strip h ξ ℓ)) X ≤ sh (redAt v d (P.K w (strip u (ξ + r * log p) ℓ))) (redAt v d X) + 13 * η := by
  obtain ⟨-, pη, pℓ, pu, ph, pw, uh, ηh⟩ := sizes T
  have pa : 0 < a := by rw [ha]; positivity
  have ex : exp ℓ ≤ 1 + 2 * η := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := ℓ) (by linarith [abs_of_pos pℓ, T.length.2, T.η_le]))).2; linarith [abs_of_pos pℓ, T.length.2]
  have sum := sum_layers (c := fun x => (h - u) * exc (redAt v ((h - u) * exp ξ * log p * P.D.ord p v) (P.K w (strip x ξ ℓ)))
      (redAt v _ X ⊔ redAt v _ (P.K w (strip u (ξ + r * log p) ℓ))))
    (e := fun x => exc (redAt v ((a - u) * exp ξ * log p * P.D.ord p v) (X ⊓ P.K w (strip x ξ ℓ))) (redAt v _ (P.K w (strip (x + a) ξ ℓ))))
    (μ := ℓ / w) pη T.η_le pu T.thin.2 ha (by positivity)
    (fun x y n l => mul_le_mul_of_nonneg_left (excess_mono₃ ((redAt v _).mono (strip_anti P n l)) le_rfl) (by linarith))
    (mul_eq_zero_of_right _ (excess_eq_zero₂.2 (le_sup_of_le_right (t.red_le pu.le (thin_lt T) pℓ.le (fits T (by linarith)))))).le (fun _ => exc_nonneg ..)
    fun x y z n ay yh m big => t.step X pr ⟨pℓ.le, T.length.2.trans T.η_le⟩ n pu.le (by linarith [mul_pos pη pu]) ay yh (fits T m)
      ((mul_le_mul_of_nonneg_right ex (by linarith)).trans_lt big)
  have total := excess_le_sum_layers T ha typ
  rw [← corank_mul_share, corank_strip P T ⟨(thin_lt T).le, le_rfl⟩] at total
  rw [K_zero, Lax.map_top, excess_top_sup, jetCorank_redAt_strip P T] at sum
  have pos := sh_nonneg (redAt v ((h - u) * exp ξ * log p * P.D.ord p v) (P.K w (strip u (ξ + r * log p) ℓ))) (redAt v _ X)
  refine le_of_mul_le_mul_left (a := h * (u * (ℓ / w))) ?_ (by positivity)
  linear_combination sum + u * total + u * (ℓ / w) * u * pos

end

theorem exists_ht_layer : ∃ k : ℕ, ∀ ⦃w : ℕ⦄ ⦃h u ξ ℓ η Q x : ℝ⦄, ThinStripHypotheses w h u ξ ℓ η Q → 0 ≤ x → x < 2 * h → ht (P.K w (strip x ξ ℓ)) ≤ Q ^ k := by
  obtain ⟨A, pA, H⟩ := exists_ht_strip P
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt A (show (1 : ℝ) < 4 by norm_num)
  refine ⟨k + 5, fun w h u ξ ℓ η Q x T n l => ?_⟩
  obtain ⟨q, -, pℓ, -, ph, -⟩ := sizes T
  have a : A ≤ Q ^ k := lt.le.trans (by gcongr)
  have b : x + x ^ 2 ≤ Q ^ 4 := by grw [l, T.thick]; nlinarith [show 16 ≤ Q ^ 2 by nlinarith]
  grw [H ξ n ⟨pℓ.le, by linarith [T.length.2, T.η_le]⟩ (fits T l), b, a, le_abs_self ξ, T.pos]; exact le_of_eq (by ring)

theorem mostly_sh : ∃ C : ℕ, ∀ ⦃w : ℕ⦄ ⦃h u ξ ℓ η Q R : ℝ⦄ ⦃X : L.Sub Unit⦄, ThinStripHypotheses w h u ξ ℓ η Q → 1 ≤ R → Bdl X → ht X ≤ R →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      letI red := redAt v ((h - u) * exp ξ * log p * P.D.ord p v)
      rk (jet (P.K w (strip h ξ ℓ)) X) ≤ rk (jet (red (P.K w (strip u (ξ + r * log p) ℓ))) (red X)) + 13 * η := by
  obtain ⟨k, H⟩ := exists_ht_layer P
  refine ⟨k + 10, fun w h u ξ ℓ η Q R X T pR b l => ?_⟩
  obtain ⟨q, pη, -, pu, ph, -, uh, ηh⟩ := sizes T
  have ηu : 4 * (η * u) ≤ u := by linear_combination 4 * u * T.η_le
  refine (Plane.Mostly.forall (S := R * Q ^ (k + 1) * Q ^ 7) fun i m => ?_).mono ?_ fun p g => (ae_good P g).mono fun v t typ r n => by
    simpa only [rk_jet] using t.sh_le (X := X) T n rfl typ
  · have := (lt_div_iff₀ (by positivity)).1 (Nat.lt_ceil.1 (Finset.mem_range.1 m))
    have b' := bdl_K_strip P (w := w) (h := i * ((1 + η) * u)) (ξ := ξ) (ℓ := ℓ) (by positivity)
    refine mostly_typical P (by positivity) (Bdl.inf b b') (bdl_K_strip P (by positivity)) ?_
    grw [ht_inf_le b b', H T (by positivity) (by linarith), H T (by positivity) (by linarith)]; linarith [(absorb q pR k).2]
  · have : h / ((1 + η) * u) + 1 ≤ Q ^ 2 := calc
      _ ≤ h / u := by field_simp; linarith
      _ ≤ _ := by grw [T.thick, ← T.thin.1]; field_simp; rfl
    grw [Finset.card_range, Nat.ceil_lt_add_one (by positivity), this]; exact le_of_eq (by ring)

theorem mostly_grows : ∃ C : ℕ, ∀ ⦃w : ℕ⦄ ⦃h u ξ ℓ η Q R : ℝ⦄ ⦃X Y : L.Sub Unit⦄, ThinStripHypotheses w h u ξ ℓ η Q → 1 ≤ R → Bdl X ∧ ht X ≤ R → Bdl Y ∧ ht Y ≤ R →
    P.Mostly (R * Q ^ C) fun p v => ∀ r > (0 : ℕ),
      letI red := redAt v ((h - u) * exp ξ * log p * P.D.ord p v)
      Grows (14 * η) (jet (P.K w (strip h ξ ℓ)) X) (jet _ Y) (jet (red (P.K w (strip u (ξ + r * log p) ℓ))) (red X)) (jet _ (red Y)) := by
  obtain ⟨k, H⟩ := exists_ht_layer P; obtain ⟨C, M⟩ := mostly_sh P
  refine ⟨k + C + 9, fun w h u ξ ℓ η Q R X Y T pR ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨q, pη, pℓ, pu, ph, -, uh, ηh⟩ := sizes T; obtain ⟨one, big⟩ := absorb q pR k
  have b := bdl_K_strip P (w := w) (ξ := ξ) (ℓ := ℓ) ph.le; have hb := H T ph.le (by linarith)
  have pQ : 0 < Q := by positivity
  have pR' : 1 ≤ R * Q ^ (k + 1) := by linarith
  refine (((M T pR' (Bdl.sup x y) (by linarith [ht_sup_le x y])).and
    (M T pR' (Bdl.inf (Bdl.sup x b) y) (by linarith [ht_sup_le x b, ht_inf_le (Bdl.sup x b) y]))).and
    ((mostly_typical P pQ x y (big.trans' (by linarith))).and (mostly_typical P pQ x b (big.trans' (by linarith))))).mono ?_
      fun p g => (ae_good P g).mono fun v t ⟨⟨sup, inf⟩, t₁, t₂⟩ r n => ?_
  · have l {i} (l : i ≤ C + 7) : Q ^ i ≤ Q ^ (C + 7) := pow_le_pow_right₀ (by linarith) l
    linear_combination R * Q ^ (k + 1) * (2 * l (i := C) le_self_add + 2 * l (i := 7) le_add_self + Q ^ (C + 7) * q)
  replace sup := sup r n; replace inf := inf r n
  have le := t.red_le (w := w) (ξ := ξ) (r := r) pu.le (thin_lt T) pℓ.le (fits T (by linarith))
  let red := redAt v ((h - u) * exp ξ * log p * P.D.ord p v)
  let F (X : L.Sub Unit) := jet (red (P.K w (strip u (ξ + r * log p) ℓ))) (red X)
  have near {X Y} (typ : Typical P Q X Y p v) : exc (F (X ⊔ Y)) (F X ⊔ F Y) ≤ η := by
    rw [← jet_sup]
    refine (excess_jet_le T le_rfl (jetCorank_redAt_strip P T _) _ _).trans (cube_mul_le T ?_)
    rw [excess_of_ge₂ (red.sup_le X Y), Spec.rk_eq]; exact typ _ (le_depth T (by nlinarith only [uh, ηh, pu, T.η_le]))
  generalize P.K w (strip h ξ ℓ) = K at *
  refine ⟨by rw [← jet_sup]; linarith [near t₁, rk_le_rk_add_excess (F (X ⊔ Y)) (F X ⊔ F Y)], ?_⟩
  have e := near t₂
  rw [sup_of_le_left (b := F K) (jet_le_iff.2 (le_sup_of_le_right le))] at e
  rw [inf_comm, jet_inf _ le_sup_right, show jet K (X ⊔ K) = jet K X by ext1; simp, inf_comm] at inf
  have m : Monotone F := fun _ _ l => (jet _).mono (red.mono l)
  linarith [excess_inf_right_le (F (X ⊔ K)) (F X) (F Y), rk_le_rk_add_excess (F (X ⊔ K) ⊓ F Y) (F X ⊓ F Y),
    rk_mono ((m.map_inf_le Y (X ⊔ K)).trans_eq (inf_comm ..))]

end FiniteCoverTheory.Probes.Layers
