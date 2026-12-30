import Gln.GaussianModel.FiniteCovers.Averages.Thresholds
import Gln.GaussianModel.FiniteCovers.Averages.RandomMarkings

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Real Set
open GaussianFoundations.Integers (PrimePlace)
open scoped BigOperators

variable {L : Lin} [World L] {Z Z' : Flow} {ι A : Type}

structure Loads.Picks (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag) (M : Z → L.SubspaceFlag) : Prop where
  measurable : SqMeasurable M
  out (ζ) : M ζ = 0 ∨ ∃ i ∈ W.index, W.κ i ζ ≠ 0 ∧ M ζ = m i ζ

theorem Loads.Picks.isMarking {W : Loads Z ι} {m M} {B ξ : ℝ} (h : W.Picks (L := L) m M) (k : ConstantMarks B m)
    (s : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ ξ) : IsMarking B ξ M := by
  have y : IsYoung (· ^ 4) := ⟨Even.convexOn_pow (by decide), by simp, fun _ => by positivity⟩
  refine ⟨h.1, fun ζ => ?_, fun ζ => ?_, fun ζ => ?_, fun {ζ} => ?_⟩ <;> obtain e | ⟨i, a, n, e⟩ := h.2 ζ <;> rw [e]
  exacts [height_eq_zero.1 (by simp), k.neutral i ζ, by simp, k.mean_eq .., by rw [MomentLE, ← cost_differenceMean_zero _ (by fun_prop), y.cost_diffMean_self]; simp, k.moment ..,
    by simp, fun _ => s i a ζ n]

structure Loads.Within (W : Loads Z ι) (J ξ : ℝ) (m : ι → Z → L.SubspaceFlag) : Prop where
  measurable (i) : SqMeasurable (m i)
  one : 1 ≤ J
  card : W.index.card ≤ J
  price : W.price ∈ Icc J⁻¹ J
  norm (i ζ) : ‖m i ζ‖ ≤ J
  reach : ξ ∈ Icc 0 J
  support : ∀ i ∈ W.index, ∀ ζ, W.κ i ζ ≠ 0 → |Z.pos ζ| ≤ ξ

theorem Loads.Within.bddFlags {W : Loads Z ι} {J ξ m} (h : W.Within (L := L) J ξ m) (i) : BddFlags (m i) := ⟨h.1 i, _, h.norm i⟩

theorem Loads.Picks.norm_le {W : Loads Z ι} {J ξ m M} (h : W.Picks (L := L) m M) (k : W.Within J ξ m) (ζ) : ‖M ζ‖ ≤ J := by
  obtain e | ⟨i, -, -, e⟩ := h.2 ζ <;> simp [e, k.norm, zero_le_one.trans k.one]

theorem Loads.Picks.support {W : Loads Z ι} {J ξ m M} (h : W.Picks (L := L) m M) (k : W.Within J ξ m) (ζ) (n : M ζ ≠ 0) : |Z.pos ζ| ≤ ξ :=
  ((h.2 ζ).resolve_left n).elim fun i h => k.support i h.1 ζ h.2.1

namespace Averages

theorem sq_expect_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) : (𝔼 c, f c) ^ 2 ≤ 𝔼 c, f c ^ 2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq .univ (fun _ => 1) f

def core (ξ : ℝ) (ζ : Z) : ℝ := if |Z.pos ζ| ≤ ξ then 1 else 0

@[fun_prop] theorem confined_core (ξ) : Confined (core (Z := Z) ξ) :=
  ⟨⟨.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const, 1, by grind [core]⟩, ξ, by grind [core]⟩

variable [Fintype A] {ξ s J : ℝ}

@[simps] def share (p : 0 < s) (ξ : ℝ) (w : A → Z → ℝ) (h : (∀ a, Measurable (w a)) ∧ (∀ a ζ, 0 ≤ w a ζ) ∧ ∀ ζ, ∑ a, w a ζ = 1) : Loads Z A where
  index := .univ
  κ a ζ := core ξ ζ * s * w a ζ
  price := s
  confined a := ((confined_core ξ).mul (.const s)).mul
    ⟨h.1 a, 1, fun ζ => (abs_of_nonneg (h.2.1 ..)).trans_le (h.2.2 ζ ▸ Finset.single_le_sum (fun a _ => h.2.1 a ζ) (Finset.mem_univ a))⟩
  nonneg a ζ := mul_nonneg (by unfold core; positivity) (h.2.1 ..)
  price_pos := p
  leStrengthBoundPrice ζ := by rw [← Finset.mul_sum, h.2.2, core]; split_ifs <;> simp [p.le]

def interval (N K : ℕ) (ζ : Z) : Icc (-K : ℤ) K := projIcc _ _ (by simp) ⌊N * Z.pos ζ⌋

theorem measurable_interval (N K) : Measurable (interval (Z := Z) N K) := Measurable.of_discrete.comp (Measurable.floor (by fun_prop))

theorem steady_glue {q : Onto Z Z'} {ρ δ : ℝ} {M : A → Z → L.SubspaceFlag} {N K : ℕ} (n : 0 < N) (p : 0 ≤ ρ) (h : ∀ a, IsAlmostTranslationInvariantOn q ρ δ (M a)) (b : ∀ a ζ, ‖M a ζ‖ ≤ J)
    (c : Icc (-K : ℤ) K → A) : IsAlmostTranslationInvariantOn q ρ (Fintype.card A * δ + (2 * K + 1) * (2 * ρ * (2 * J))) fun ζ => M (c (interval N K ζ)) ζ := by
  choose e i l h using h
  have z (a ζ) : 0 ≤ e a ζ := (d2_nonneg ..).trans (h a ζ 1 (by simpa))
  let f (k : ℤ) := (Z.pos ⁻¹' Metric.closedBall (k / N) ρ).indicator fun _ => 2 * J
  have u (x) := Z.measurable_pos (measurableSet_closedBall (x := x) (ε := ρ))
  have v (x) := Z.volume_preimage_pos (measurableSet_closedBall (x := x) (ε := ρ))
  have j (k) : Integrable (f k) := (integrableOn_const (by simp [v, ENNReal.mul_eq_top])).integrable_indicator (u _)
  have z' (k ζ) : 0 ≤ f k ζ := indicator_nonneg (fun _ _ => by linarith [(Flag.norm_nonneg _).trans (b (c (interval N K ζ)) ζ)]) ζ
  have I := integrable_finsetSum .univ fun a _ => i a
  have I' := integrable_finsetSum (.Icc (-K : ℤ) K) fun k _ => j k
  refine ⟨_, I.fun_add I', ?_, fun ζ u d => ?_⟩
  · rw [integral_add I I', integral_finsetSum _ fun a _ => i a, integral_finsetSum _ fun k _ => j k]
    refine add_le_add ((Finset.sum_le_sum fun a _ => l a).trans (by simp)) ?_
    simp [f, integral_indicator_const _ (u _), Measure.real, v, p, show (K + 1 + K : ℤ).toNat = 2 * K + 1 by omega]
  by_cases x : interval N K (ζ * u) = interval N K ζ
  · dsimp only; rw [x]
    exact le_add_of_le_of_nonneg ((h _ ζ u d).trans (Finset.single_le_sum (fun a _ => z a ζ) (Finset.mem_univ _))) (Finset.sum_nonneg fun k _ => z' k ζ)
  obtain ⟨k, m, x⟩ : ∃ k ∈ Finset.Icc (-K : ℤ) K, ¬(k ≤ ⌊N * Z.pos (ζ * u)⌋ ↔ k ≤ ⌊N * Z.pos ζ⌋) := by
    refine ⟨max (interval N K (ζ * u)).1 (interval N K ζ).1, ?_⟩
    simp only [interval, Subtype.ext_iff, coe_projIcc, Finset.mem_Icc] at x ⊢; omega
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun a _ => z a ζ) (le_trans ?_ (Finset.single_le_sum (fun k _ => z' k ζ) m))
  have y := (Z'.abs_pos_sub_le ..).trans d
  simp only [Int.le_floor, ← div_le_iff₀' (Nat.cast_pos (α := ℝ).2 n), Z.pos_mul, q.pos_hom, Z'.pos_one] at x y
  dsimp only [f]
  grw [indicator_of_mem (by rw [mem_preimage, Metric.mem_closedBall, Real.dist_eq]; generalize (k / N : ℝ) = r at x; clear * - x y; grind),
    d2_le_norm_add, b, b]; linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z)

theorem mixed_share_eq [DecidableEq A] {M : A → Z → L.SubspaceFlag} {c : Z → A} (p : 0 < s) (w) (h : ∀ a, BddFlags (M a)) (k : BddFlags fun ζ => M (c ζ) ζ)
    (l : ∀ a ζ, M a ζ ≠ 0 → |Z.pos ζ| ≤ ξ) (t z) :
    T.mixed (share p ξ (fun a ζ => if c ζ = a then 1 else 0) w) M t z = s • T.avg (fun ζ => M (c ζ) ζ) t z := by
  let V : Loads Z Unit := share p ξ (fun _ _ => 1) (by simp)
  have a := T.d2_mixed_transport (share p ξ _ w) V h (fun _ => k) t z rfl .zero (by simp [V])
  rw [T.total_zero, T.mixed_eq_avg V t z (i := ()) (U := {ζ | |Z.pos ζ| ≤ ξ}) k rfl (by ext; simp [V, core, indicator]),
    (indicator_eq_self (s := {ζ | |Z.pos ζ| ≤ ξ})).2 fun ζ => l (c ζ) ζ] at a
  exact d2_eq_zero.1 (a.antisymm (d2_nonneg ..))

theorem exists_far : ∃ C : ℝ, ∀ {A : Type} [Fintype A] [Nonempty A] {M : A → Z → L.SubspaceFlag} {s ξ : ℝ} {J N : ℕ} (p : 0 < s) (w), (∀ a, BddFlags (M a)) →
    (∀ a ζ, ‖M a ζ‖ ≤ J) → (∀ a ζ, M a ζ ≠ 0 → |Z.pos ζ| ≤ ξ) → ξ ≤ J → 0 < N → ∀ t z, C * exp (-(Z.pos z - ξ) / 4) ≤ (N : ℝ)⁻¹ →
    𝔼 c : _ → A, d2 (T.mixed (share p ξ (fun _ _ => (Fintype.card A : ℝ)⁻¹) w) M t z) (s • T.avg (fun ζ => M (c (interval N (N * J) ζ)) ζ) t z) ^ 2 ≤
      (2 * (N * J) + 1) * (4 * s * J / N) ^ 2 := by
  classical
  refine (weights_interval D).imp fun C ⟨c₀, W⟩ A _ _ M s ξ J N p w h b l j n t z far => ?_
  have n' : (0 : ℝ) < N := by simpa
  let : MeasurableSpace A := ⊤
  have I := measurable_interval (Z := Z) N (N * J)
  have B (P : Icc (-(N * J : ℕ) : ℤ) (N * J : ℕ) → Prop) [DecidablePred P] : BddReal fun ζ : Z => if P (interval N (N * J) ζ) then 1 else 0 :=
    BddReal.comp (f := fun l => if P l then 1 else 0) ⟨.of_discrete, 1, by grind⟩ I
  let g (l) (ζ : Z) := core ξ ζ * s * if interval N (N * J) ζ = l then 1 else 0
  have G (l) : Confined (g l) := ((confined_core ξ).mul (.const s)).mul (B (· = l))
  have g₀ (l ζ) : g l ζ ∈ Icc 0 s := by simp only [g, core]; split_ifs <;> simp [p.le]
  have small (l) : T.total (g l) z ≤ s * (2 / N) := by
    refine (T.total_le_weights (a := max (l.1 / N : ℝ) (-ξ)) (b := max (l.1 / N : ℝ) (-ξ) + (N : ℝ)⁻¹) (fun ζ => (abs_of_nonneg (g₀ l ζ).1).trans_le (g₀ l ζ).2)
      (fun ζ x => ?_) z).trans (mul_le_mul_of_nonneg_left ?_ p.le)
    · obtain ⟨rfl, x, -⟩ : interval N (N * J) ζ = l ∧ |Z.pos ζ| ≤ ξ ∧ s ≠ 0 := by simpa [g, core] using x
      obtain ⟨x, y⟩ := abs_le.1 x
      rw [interval, projIcc_of_mem _ ⟨Int.le_floor.2 (by push_cast; nlinarith), Int.floor_le_iff.2 (by push_cast; nlinarith)⟩]
      exact ⟨max_le ((div_le_iff₀' n').2 (Int.floor_le _)) x, by grw [← le_max_left]; field_simp; exact (Int.lt_floor_add_one _).le⟩
    · have := le_of_abs_le (W (Z.pos z + max (l.1 / N : ℝ) (-ξ)) (Z.pos z + (max (l.1 / N : ℝ) (-ξ) + (N : ℝ)⁻¹)) _ (by simp) Ioo_subset_Icc_self le_rfl)
      replace := this.trans (le_trans (by grw [← le_max_right]; rfl) far)
      rw [div_eq_mul_inv 2]; linarith
  have r := T.mixed_random (share p ξ _ w) h t z (ϖ := fun _ _ => (Fintype.card A : ℝ)⁻¹) (k := fun l (a i : A) ζ => g l ζ * if a = i then 1 else 0)
    (ε := fun _ => 4 * s * J / N) (fun c => share p ξ (fun a ζ => if c (interval N (N * J) ζ) = a then 1 else 0) ⟨fun a => (B (c · = a)).1, fun _ _ => by positivity, by simp⟩)
    (by simp) (by simp) (fun l _ _ => (G l).mul (.const _)) (fun _ => rfl) (fun _ => rfl)
    (fun c i _ ζ => by rw [Fintype.sum_eq_single (interval N (N * J) ζ) fun _ n => by simp [g, n.symm]]; simp [g])
    (fun i _ ζ => by simp only [← Finset.mul_sum]; simp [g, mul_comm]) fun l a a' => by
      refine (Finset.sum_le_sum (g := fun i => ((if a = i then 1 else 0) + if a' = i then 1 else 0) * J * T.total (g l) z) fun i _ => ?_).trans ?_
      · rw [← T.total_const_mul]
        refine T.total_mono ((((G l).mul (.const _)).sub ((G l).mul (.const _))).abs.mul (h i).norm) ((G l).mul_left (.const _)) (fun ζ => ?_) z
        have := (g₀ l ζ).1
        grw [b, ← mul_sub, abs_mul, abs_of_nonneg this, mul_rotate]; gcongr; split_ifs <;> simp
      · grw [← Finset.sum_mul, small]; simp [← Finset.sum_mul, Finset.sum_add_distrib]; exact le_of_eq (by ring)
  convert r.1.trans r.2 using 1
  · rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mixed_share_eq T (c := fun ζ => c (interval N (N * J) ζ)) p _ h
      ⟨.choice (fun a => (h a).1) ((Measurable.of_discrete (f := c)).comp I), _, fun _ => b ..⟩ l, d2_comm]; simp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_Icc, Int.card_Icc, show ((N * J : ℕ) + 1 - -(N * J : ℕ) : ℤ).toNat = 2 * (N * J) + 1 by omega]; simp

theorem exists_ordinary : ∃ C : ℝ, ∀ {Z' : Flow} {ι : Type} (q : Onto Z Z') {W : Loads Z ι} {m : ι → Z → L.SubspaceFlag} {J n : ℕ} {ξ ρ δ : ℝ} {e : Z → ℝ},
    W.Within J ξ m → 0 < n → 0 ≤ ρ → 0 ≤ δ → Integrable e → ∫ ζ, e ζ ≤ δ →
    (∀ i ∈ W.index, ∀ ζ u, dist (q u) 1 ≤ ρ → |W.κ i (ζ * u) - W.κ i ζ| + W.κ i ζ * d2 (m i (ζ * u)) (m i ζ) ≤ e ζ) →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Ω → Z → L.SubspaceFlag), (∀ c, W.Picks m (M c)) ∧
      (∀ c, IsAlmostTranslationInvariantOn q ρ (17 * J ^ 4 * n ^ 4 * δ + 12 * J ^ 2 * n ^ 2 * ρ) (M c)) ∧ ∀ t z, C * exp (-(Z.pos z - ξ) / 4) ≤ ((n : ℝ) ^ 2)⁻¹ →
        𝔼 c, d2 (T.mixed W m t z) (W.price • T.avg (M c) t z) ≤ 31 * J ^ 4 / n := by
  refine (exists_far T).imp fun C far Z' ι q W m J n ξ ρ δ e h n₀ ρ₀ δ₀ I l steady => ?_
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have p := W.price_pos
  have one := h.one
  have n₁ : (1 : ℝ) ≤ n := by simpa
  have : NeZero n := ⟨n₀.ne'⟩
  have w : 0 < W.price / n ^ 2 := by positivity
  choose r R S using fun a : ℕ => exists_threshold W q one h.card h.norm ρ₀ δ₀ I l w steady (a * (W.price / n ^ 2))
  let M (a : Fin (n ^ 2)) := pick W m (r a)
  have P (a) : W.Picks m (M a) := ⟨sqMeasurable_pick W h.1 _, pick_cases W m _⟩
  have B (a) : BddFlags (M a) := ⟨(P a).1, _, (P a).norm_le h⟩
  refine ⟨_ → Fin (n ^ 2), inferInstance, inferInstance, fun c ζ => M (c (interval (n ^ 2) (n ^ 2 * J) ζ)) ζ,
    fun c => ⟨.choice (fun a => (P a).1) ((Measurable.of_discrete (f := c)).comp (measurable_interval _ _)), fun ζ => (P _).2 ζ⟩, fun c => ?_, fun t z f => ?_⟩
  · refine (steady_glue (M := M) (by positivity) ρ₀ (fun a => S a) (fun a => (P a).norm_le h) c).imp fun e k => ⟨k.1, k.2.1.trans (add_le_add ?_ ?_), k.2.2⟩
    · grw [← h.price.1]; simp; field_simp; rfl
    · nth_grw 1 [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) n₁) one]; push_cast; exact le_of_eq (by ring)
  have u : (∀ _ : Fin (n ^ 2), Measurable fun _ : Z => (Fintype.card (Fin (n ^ 2)) : ℝ)⁻¹) ∧ (Fin (n ^ 2) → Z → 0 ≤ (Fintype.card (Fin (n ^ 2)) : ℝ)⁻¹) ∧
    (Z → ∑ _ : Fin (n ^ 2), (Fintype.card (Fin (n ^ 2)) : ℝ)⁻¹ = 1) := by simp
  have a := far (N := n ^ 2) p u B (fun a => (P a).norm_le h) (fun a => (P a).support h) h.reach.2 (by positivity) t z (by simpa using f)
  have b := T.d2_mixed_transport W (share p ξ _ u) h.bddFlags B t z rfl ((confined_core ξ).mul (.const (J * (2 * (W.price / n ^ 2) * J)))) fun ζ F d d₀ z₀ lip => by
    by_cases x : |Z.pos ζ| ≤ ξ; swap
    · rw [Finset.sum_eq_zero fun i a => mul_eq_zero_of_left (of_not_not (mt (h.support i a ζ) x)) _]; simp [core, x]
    simp only [share_index, share_κ, core, x, ite_true, one_mul, Fintype.card_fin, Nat.cast_pow, ← div_eq_mul_inv, M, apply_pick W m z₀]
    nth_grw 1 [← h.card]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i a => ?_
    have k (x) (l : x ∈ Icc 0 W.price) := count_thresholds (N := n ^ 2) (r := r) (x := x) w (by simpa only [add_one_mul] using R)
      (by rwa [Nat.cast_pow, mul_div_cancel₀ _ (by positivity)])
    have lo : 0 ≤ below W i ζ := Finset.sum_nonneg fun _ _ => W.nonneg ..
    have hi := (below_add_le W (ζ := ζ) a fun _ h _ => h).trans (W.leStrengthBoundPrice ζ)
    have := W.nonneg i ζ
    rw [← Finset.sum_mul, ← sub_mul, Finset.sum_sub_distrib, mul_assoc]
    refine (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul ?_ (by grw [← h.norm i ζ]; simpa [z₀] using lip (m i ζ) 0) (by simp) (by positivity)))
    have k₁ := abs_le.1 (k (below W i ζ) ⟨lo, by linarith⟩); have k₂ := abs_le.1 (k _ ⟨by linarith, hi⟩)
    rw [Finset.sum_range] at k₁ k₂
    exact abs_le.2 ⟨by linarith, by linarith⟩
  grw [T.total_mul_const, T.total_le (B := 1) (by grind [core]) h.reach.1 (by grind [core]), h.reach.2] at b
  refine (Finset.expect_le_expect fun c _ => d2_triangle _ (T.mixed (share p ξ _ u) M t z) _).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const, show 31 * (J : ℝ) ^ 4 / n = 24 * J ^ 4 / n + 7 * J ^ 4 / n by ring]
  refine add_le_add (b.trans ?_) (abs_le_of_sq_le_sq' ((sq_expect_le _).trans (a.trans ?_)) (by positivity)).2
  · grw [h.price.2]; field_simp; nlinarith
  · grw [h.price.2]; push_cast; field_simp
    nlinarith [one_le_pow₀ (n := 2) n₁, le_self_pow₀ (n := 4) one (by simp)]

end Averages
end FiniteCoverTheory
