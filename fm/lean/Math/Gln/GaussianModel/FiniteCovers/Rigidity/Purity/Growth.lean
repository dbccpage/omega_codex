import Gln.GaussianModel.FiniteCovers.Rigidity.IsolationHypotheses
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.PlaceFilter
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.PowerSums

namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Real
variable {C β ξ x : ℝ} {t : Nat.Primes → ℝ}

theorem exists_of_typical (c : 0 < C) : Typical C t ξ x → ∃ q : Nat.Primes, |log q - ξ| ≤ C ∧ x ≤ t q := fun ⟨_, h, l⟩ =>
  Exists.imp h (Finset.nonempty_of_sum_ne_zero ((inv_pos.2 c).trans_le l).ne')

variable (C t β) in
structure IsRate : Prop where
  above : ∀ γ > β, ∀ᶠ ξ in atTop, ¬Typical C t ξ (exp (γ * ξ))
  below : ∀ γ < β, ∃ᶠ ξ in atTop, Typical C t ξ (exp (γ * ξ))

theorem exists_rate {A : ℕ} (c : 0 < C) (b : ∀ᶠ p in cofinite, t p ≤ p ^ A) (n : ∃ γ, ∃ᶠ ξ in atTop, Typical C t ξ (exp (γ * ξ))) : ∃ β, IsRate C β t := by
  let s := {γ | ∃ᶠ ξ in atTop, Typical C t ξ (exp (γ * ξ))}
  refine ⟨sSup s, fun γ l => not_frequently.1 (notMem_of_csSup_lt (s := s) l ⟨A + 1, fun γ h => ?_⟩), fun γ l => ?_⟩
  · obtain ⟨a, b⟩ := eventually_log b
    obtain ⟨ξ, h, p, l, l'⟩ := (Frequently.and_eventually h ((eventually_gt_atTop 0).and ((eventually_gt_atTop (a + C)).and (eventually_gt_atTop (A * C))))).exists
    obtain ⟨q, n, h⟩ := exists_of_typical c h
    have := h.trans (b q (by linarith [neg_le_of_abs_le n]))
    rw [← exp_log (x := q) (mod_cast q.2.pos), ← exp_nat_mul, exp_le_exp] at this
    nlinarith [le_of_abs_le n, A.cast_nonneg (α := ℝ)]
  · obtain ⟨γ', h, l⟩ := exists_lt_of_lt_csSup n l
    exact Frequently.mp h ((eventually_gt_atTop 0).mono fun _ _ h => h.mono c le_rfl (by gcongr))

variable (C t β) in
structure Leading (ξ y : ℕ → ℝ) : Prop where
  recedes : Tendsto ξ atTop atTop
  typical (j) : Typical C t (ξ j) (exp (y j))
  le (B) : ∀ᶠ j in atTop, ∀ ξ' y', |ξ' - ξ j| ≤ B → Typical C t ξ' (exp y') → y' ≤ y j + β * (ξ' - ξ j) + 2

theorem Leading.comp {ξ y e} (h : Leading C β t ξ y) (k : Tendsto e atTop atTop) : Leading C β t (ξ ∘ e) (y ∘ e) :=
  ⟨h.1.comp k, fun _ => h.2 _, fun B => k.eventually (h.3 B)⟩

theorem IsRate.bound (h : IsRate C β t) (c : 0 < C) {γ} (l : β < γ) : ∃ K, ∀ ξ y, Typical C t ξ (exp y) → y ≤ γ * ξ + K := by
  obtain ⟨a, h⟩ := eventually_atTop.1 (h.above γ l)
  obtain ⟨K, k⟩ := ((finite_log_le (a + C)).image fun q => t q - γ * log q + |γ| * C).bddAbove
  refine ⟨max K 0, fun ξ y m => ?_⟩
  rcases le_total a ξ with l | l
  · exact le_of_not_ge fun n => h ξ l (m.mono c le_rfl (exp_le_exp.2 (by linarith [le_max_right K 0])))
  obtain ⟨q, n, m⟩ := exists_of_typical c m
  have : γ * (log q - ξ) ≤ |γ| * C := (le_abs_self _).trans (by grw [abs_mul, n])
  have : t q - γ * log q + |γ| * C ≤ K := k ⟨q, show log q ≤ _ by linarith [le_of_abs_le n], rfl⟩
  linarith [add_one_le_exp y, le_max_left K 0]

theorem IsRate.exists_peak (h : IsRate C β t) (c : 0 < C) {δ : ℝ} (d : 0 < δ) (a : ℝ) : ∃ ξ ≥ a, ∃ y, Typical C t ξ (exp y) ∧
    ∀ ξ' y', Typical C t ξ' (exp y') → y' ≤ y + β * (ξ' - ξ) + 1 + δ * |ξ' - ξ| := by
  obtain ⟨K, k⟩ := h.bound c (lt_add_of_pos_right β d)
  obtain ⟨u, m, big⟩ := ((h.below (β - δ / 2) (by linarith)).and_eventually
    ((tendsto_id.const_mul_atTop d).eventually_ge_atTop (4 * δ * a + 2 * K + 2))).exists
  let s := (fun v : ℝ × ℝ => v.2 - β * v.1 - δ * |v.1 - u|) '' {v | Typical C t v.1 (exp v.2)}
  have le (ξ y) (m : Typical C t ξ (exp y)) : y - β * ξ - δ * |ξ - u| ≤ sSup s :=
    le_csSup ⟨K + δ * u, Set.forall_mem_image.2 fun v m => by nlinarith [k _ _ m, le_abs_self (v.1 - u)]⟩ ⟨(ξ, y), m, rfl⟩
  obtain ⟨_, ⟨⟨ξ, y⟩, n, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := s) ⟨_, (u, _), m, rfl⟩ (sub_one_lt _)
  dsimp at l n big
  exact ⟨ξ, le_of_mul_le_mul_left (by nlinarith [le _ _ m, k _ _ n, neg_le_abs (ξ - u), show δ * |u - u| = 0 by simp]) d, y, n,
    fun ξ' y' m => by nlinarith [le _ _ m, abs_sub_le ξ' ξ u]⟩

theorem IsRate.exists_leading (h : IsRate C β t) (c : 0 < C) : ∃ ξ y, Leading C β t ξ y := by
  choose ξ l y m k using fun j : ℕ => h.exists_peak c j.one_div_pos_of_nat j
  refine ⟨ξ, y, tendsto_atTop_mono l tendsto_natCast_atTop_atTop, m, fun B => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with j l ξ' y' n m
  have : 1 / (j + 1) * |ξ' - ξ j| ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  linarith [k j _ _ m]

variable {t : Nat.Primes → ℕ → ℝ} (h : NotIsolated C t)
include h

theorem norm_le_rate : ∀ᶠ p : Nat.Primes in cofinite, ∀ s : Multiset ℂ, (∀ r, t p r = ‖(s.map (· ^ r)).sum‖) →
    ∀ γ, (∀ᶠ ξ in atTop, ¬Typical C (t · 1) ξ (exp (γ * ξ))) → ∀ α ∈ s, ‖α‖ ≤ exp (γ * log p) := by
  filter_upwards [h.powers] with p k s e γ n α
  refine SlidingFunctions.Traces.norm_le_of_sums' (exp_pos _) fun c one => ?_
  have c₀ : 0 < c := by linarith
  have : (fun r : ℕ => (s.map (· ^ r)).sum) =O[atTop] ((c * exp (γ * log p)) ^ ·) := .of_norm_eventuallyLE <| by
    filter_upwards [k _ (log_pos one), (tendsto_natCast_atTop_atTop.atTop_mul_const p.2.log_pos).eventually n] with r k n
    refine le_of_not_ge fun l => n (k.mono h.pos le_rfl ?_)
    rwa [le_div_iff₀' (exp_pos _), e, mul_left_comm, mul_comm (log c), exp_nat_mul, exp_nat_mul, exp_log c₀, ← mul_pow]
  simpa [abs_of_pos c₀] using (Asymptotics.isBigO_nat_atTop_iff (by simp [c₀.ne'])).1 this

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ξ y : ℕ → ℝ}

theorem usual_typical (r : Tendsto ξ atTop atTop) (B) : ∀ᶠ x in usual D ξ B, Typical C (t · 1) (log x.2.1) (t x.2.1 1 / C) := by
  have (k : ℤ) : Rarely D (ξ · + k) 1 fun _ ω => ¬Typical C (t · 1) (log ω.1) (t ω.1 1 / C) := ENNReal.tendsto_nhds_zero.2 fun ε p => by
    obtain ⟨δ, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    filter_upwards [(tendsto_atTop_add_const_right _ (k : ℝ) r).eventually (h.primes δ (by simpa using p))] with j m
    have f : {p : Nat.Primes | |log p - (ξ j + k)| ≤ 1 ∧ ¬Typical C (t · 1) (log p) (t p 1 / C)}.Finite :=
      (finite_log_le (1 + (ξ j + k))).subset fun p m => show log p ≤ _ from sub_le_iff_le_add.1 (le_of_abs_le m.1)
    obtain ⟨s, e⟩ := f.exists_finset
    grw [← l, ← m s fun p => (e p).1, ← weights_finset (D := D)]
    exact measure_mono fun ω => (e ω.1).2
  have (k : ℤ) : ∀ᶠ x in usual D ξ B, |log x.2.1 - (ξ x.1 + k)| ≤ 1 → Typical C (t · 1) (log x.2.1) (t x.2.1 1 / C) :=
    usual_iff.2 (rarely_mono (this k) fun _ _ m => Classical.not_imp.1 m.2)
  filter_upwards [(Set.finite_Icc ⌊-B⌋ ⌊B⌋).eventually_all.2 fun k _ => this k, usual_range] with x k n
  refine k _ ⟨Int.floor_mono (neg_le_of_abs_le n), Int.floor_mono (le_of_abs_le n)⟩ ?_
  rw [← sub_sub, Int.self_sub_floor, Int.abs_fract]
  exact (Int.fract_lt_one _).le

theorem Leading.usual_le (k : Leading C β (t · 1) ξ y) (s B : ℝ) :
    ∀ᶠ x in usual D (ξ · - s) B, t x.2.1 1 / exp (y x.1) ≤ C * exp (|β| * B + 2 - β * s) := by
  have c := h.pos
  filter_upwards [usual_typical h (ξ := (ξ · - s)) (tendsto_atTop_add_const_right _ _ k.recedes) B, usual_range, usual_of_index (k.le (B + |s|))]
    with ⟨j, p, _⟩ m n l
  dsimp at *
  rcases le_or_gt (t p 1) 0 with z | z
  · exact (div_nonpos_of_nonpos_of_nonneg z (exp_nonneg _)).trans (by positivity)
  have z := exp_log (div_pos z c)
  have := l (log p) _ (by grind) (z.symm ▸ m)
  rw [← div_le_iff₀' c, div_right_comm, ← z, ← exp_sub, exp_le_exp]
  linarith [show β * (log p - (ξ j - s)) ≤ |β| * B from (le_abs_self _).trans (by grw [abs_mul, n])]

theorem Leading.frequently (k : Leading C β (t · 1) ξ y) : ∃ᶠ x in usual D ξ C, exp (y x.1) ≤ t x.2.1 1 := fun n => by
  obtain ⟨j, l⟩ := (Tendsto.eventually_lt_const (ENNReal.ofReal_pos.2 (inv_pos.2 h.pos)) (usual_iff.1 n)).exists
  obtain ⟨s, m, b⟩ := k.typical j
  exact l.not_ge ((ENNReal.ofReal_le_ofReal b).trans ((weights_finset s).ge.trans (measure_mono fun _ i => (m _ i).imp_right not_not.2)))

end FiniteCoverTheory.Rigid.Purity
