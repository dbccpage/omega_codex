import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical

variable {p : ℕ} [Fact p.Prime]

theorem lb_one_lt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem lb_p_pos : (0 : ℝ) < p := zero_lt_one.trans lb_one_lt

theorem invPrimePow_positive (n : ℕ) : 0 < InvPrimePow₂ p n := zpow_pos lb_p_pos _

theorem invPrimePow_le_of_le {a b : ℕ} (h : a ≤ b) : InvPrimePow₂ p b ≤ InvPrimePow₂ p a :=
  zpow_le_zpow_right₀ lb_one_lt.le (neg_le_neg (by exact_mod_cast h))

theorem lb_lc_of_lev {ι Y : Type} [Fintype ι] (f : Lat p ι → Y) (n : ℕ) (h : Lev p f n) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x (InvPrimePow₂ p n), Metric.isOpen_ball, Metric.mem_ball_self (invPrimePow_positive n),
    fun y hy => h y x ?_⟩
  intro i
  have := (dist_pi_lt_iff (invPrimePow_positive n)).1 (Metric.mem_ball.1 hy) i
  rw [dist_eq_norm] at this
  exact this.le

theorem lb_ultra {x y z : ℤ_[p]} {a N : ℕ} (haN : a ≤ N) (hxy : ‖x - y‖ ≤ InvPrimePow₂ p N) :
    ‖x - z‖ ≤ InvPrimePow₂ p a ↔ ‖y - z‖ ≤ InvPrimePow₂ p a := by
  have h1 := invPrimePow_le_of_le (p := p) haN
  constructor
  · intro h
    have e : y - z = (y - x) + (x - z) := by ring
    rw [e]
    refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ h)
    rw [← neg_sub, norm_neg]
    exact hxy.trans h1
  · intro h
    have e : x - z = (x - y) + (y - z) := by ring
    rw [e]
    exact (PadicInt.nonarchimedean _ _).trans (max_le (hxy.trans h1) h)

theorem lb_sum_apply {X : Type} [TopologicalSpace X] {α : Type} (s : Finset α)
    (f : α → LocallyConstant X ℂ_[p]) (x : X) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

def lb_box (a c : ℕ) (z₀ z₁ : ℤ_[p]) : Set (Lat p (Fin 2)) :=
  {z | ‖z 0 - z₀‖ ≤ InvPrimePow₂ p a ∧ ‖z 1 - z₁‖ ≤ InvPrimePow₂ p c}

theorem lb_box_lev (a c : ℕ) (z₀ z₁ : ℤ_[p]) :
    Lev p (fun z : Lat p (Fin 2) => if z ∈ lb_box a c z₀ z₁ then (1 : ℂ_[p]) else 0)
      (max a c) := by
  intro x y h
  have e : (x ∈ lb_box a c z₀ z₁) ↔ (y ∈ lb_box a c z₀ z₁) := by
    simp only [lb_box, Set.mem_ofPred_eq]
    rw [lb_ultra (le_max_left a c) (h 0), lb_ultra (le_max_right a c) (h 1)]
  simp only [e]

def boxIndicator (a c : ℕ) (z₀ z₁ : ℤ_[p]) : LocallyConstant (Lat p (Fin 2)) ℂ_[p] :=
  ⟨_, lb_lc_of_lev _ _ (lb_box_lev a c z₀ z₁)⟩

theorem boxIndicator_apply (a c : ℕ) (z₀ z₁ : ℤ_[p]) (z : Lat p (Fin 2)) :
    boxIndicator a c z₀ z₁ z = if z ∈ lb_box a c z₀ z₁ then 1 else 0 := rfl

theorem lb_split_mem {z z₀ : ℤ_[p]} {c i : ℕ} (hi : i < p)
    (h : ‖z - (z₀ + i * (p : ℤ_[p]) ^ c)‖ ≤ InvPrimePow₂ p (c + 1)) : ‖z - z₀‖ ≤ InvPrimePow₂ p c := by
  have e : z - z₀ = (z - (z₀ + i * (p : ℤ_[p]) ^ c)) + i * (p : ℤ_[p]) ^ c := by ring
  rw [e]
  refine (PadicInt.nonarchimedean _ _).trans (max_le (h.trans (invPrimePow_le_of_le (Nat.le_succ c))) ?_)
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem lb_split_ex {z z₀ : ℤ_[p]} {c : ℕ} (h : ‖z - z₀‖ ≤ InvPrimePow₂ p c) :
    ∃ i, i < p ∧ ‖z - (z₀ + i * (p : ℤ_[p]) ^ c)‖ ≤ InvPrimePow₂ p (c + 1) := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h)
  refine ⟨(PadicInt.toZMod w).val, ZMod.val_lt _, ?_⟩
  have hs := PadicInt.toZMod_spec w
  rw [PadicInt.maximalIdeal_eq_span_p, ZMod.cast_eq_val] at hs
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 hs
  have e : z - (z₀ + ((PadicInt.toZMod w).val : ℤ_[p]) * (p : ℤ_[p]) ^ c) =
      v * (p : ℤ_[p]) ^ (c + 1) := by
    have e2 : z - z₀ = w * (p : ℤ_[p]) ^ c := hw.symm
    have e3 : ((PadicInt.toZMod w).val : ℤ_[p]) = w - v * p := by rw [hv]; ring
    rw [e3, pow_succ]
    linear_combination e2
  rw [e, PadicInt.norm_le_pow_iff_mem_span_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem lb_split_uniq {z z₀ : ℤ_[p]} {c i j : ℕ} (hi : i < p) (hj : j < p)
    (h1 : ‖z - (z₀ + i * (p : ℤ_[p]) ^ c)‖ ≤ InvPrimePow₂ p (c + 1))
    (h2 : ‖z - (z₀ + j * (p : ℤ_[p]) ^ c)‖ ≤ InvPrimePow₂ p (c + 1)) : i = j := by
  have hd : (((i : ℤ) - j : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ c ∈ Ideal.span {(p : ℤ_[p]) ^ (c + 1)} := by
    have e : (((i : ℤ) - j : ℤ) : ℤ_[p]) * (p : ℤ_[p]) ^ c =
        (z - (z₀ + j * (p : ℤ_[p]) ^ c)) - (z - (z₀ + i * (p : ℤ_[p]) ^ c)) := by push_cast; ring
    rw [e]
    exact Ideal.sub_mem _ ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h2)
      ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 h1)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hd
  have hp0 : ((p : ℤ_[p]) ^ c) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have e4 : (((i : ℤ) - j : ℤ) : ℤ_[p]) = t * p := by
    apply mul_right_cancel₀ hp0
    rw [← ht, pow_succ]; ring
  have hlt : ‖((((i : ℤ) - j : ℤ)) : ℤ_[p])‖ < 1 := by
    rw [e4, norm_mul, PadicInt.norm_p]
    have := PadicInt.norm_le_one t
    have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ lb_one_lt
    nlinarith [norm_nonneg t, inv_pos.2 (lb_p_pos (p := p))]
  have hdv := (PadicInt.norm_int_lt_one_iff_dvd _).1 hlt
  obtain ⟨q, hq⟩ := hdv
  have : q = 0 := by
    by_contra hq0
    have h5 : (p : ℤ) ≤ |(i : ℤ) - j| := by
      rw [hq, abs_mul, abs_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
    have : |(i : ℤ) - j| < p := by rw [abs_lt]; constructor <;> omega
    omega
  subst this
  omega

theorem lb_ind_split (z z₀ : ℤ_[p]) (c : ℕ) :
    (if ‖z - z₀‖ ≤ InvPrimePow₂ p c then (1 : ℂ_[p]) else 0) =
      ∑ i ∈ Finset.range p, if ‖z - (z₀ + i * (p : ℤ_[p]) ^ c)‖ ≤ InvPrimePow₂ p (c + 1) then 1 else 0 := by
  by_cases h : ‖z - z₀‖ ≤ InvPrimePow₂ p c
  · obtain ⟨i, hi, hz⟩ := lb_split_ex h
    rw [if_pos h, Finset.sum_eq_single i]
    · rw [if_pos hz]
    · intro j hj hji
      rw [if_neg]
      intro hz'
      exact hji (lb_split_uniq (Finset.mem_range.1 hj) hi hz' hz)
    · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro hz
    exact h (lb_split_mem (Finset.mem_range.1 hi) hz)

theorem boxIndicator_eq_sum_fst (a c : ℕ) (z₀ z₁ : ℤ_[p]) :
    boxIndicator a c z₀ z₁ = ∑ i ∈ Finset.range p, boxIndicator (a + 1) c (z₀ + (i : ℤ_[p]) * (p : ℤ_[p]) ^ a) z₁ := by
  ext z
  rw [lb_sum_apply]
  simp only [boxIndicator_apply, lb_box, Set.mem_ofPred_eq]
  by_cases hB : ‖z 1 - z₁‖ ≤ InvPrimePow₂ p c
  · simp only [hB, and_true]
    exact lb_ind_split (z 0) z₀ a
  · simp only [hB, and_false, ↓reduceIte, Finset.sum_const_zero]

theorem boxIndicator_eq_sum_snd (a c : ℕ) (z₀ z₁ : ℤ_[p]) :
    boxIndicator a c z₀ z₁ = ∑ i ∈ Finset.range p, boxIndicator a (c + 1) z₀ (z₁ + (i : ℤ_[p]) * (p : ℤ_[p]) ^ c) := by
  ext z
  rw [lb_sum_apply]
  simp only [boxIndicator_apply, lb_box, Set.mem_ofPred_eq]
  by_cases hA : ‖z 0 - z₀‖ ≤ InvPrimePow₂ p a
  · simp only [hA, true_and]
    exact lb_ind_split (z 1) z₁ c
  · simp only [hA, false_and, ↓reduceIte, Finset.sum_const_zero]

theorem lb_norm_p_c : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← Padic.norm_p, ← PadicComplex.norm_extends']
  congr 1
  exact (map_natCast (algebraMap ℚ_[p] ℂ_[p]) p).symm

theorem lb_step {x y : ℂ_[p]} {D : ℝ} (h : ‖x - p * y‖ ≤ D) : ‖x‖ ≤ max D ((p : ℝ)⁻¹ * ‖y‖) := by
  have e : x = (x - p * y) + p * y := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h ?_)
  rw [norm_mul, lb_norm_p_c]

theorem lb_sum_le {α : Type} (s : Finset α) (f : α → ℂ_[p]) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i ∈ s, ‖f i‖ ≤ D) : ‖∑ i ∈ s, f i‖ ≤ D :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hD h

theorem lb_descent (ν : Dist p (Lat p (Fin 2))) (K : ℕ) (D R₀ : ℝ) (hD : 0 < D)
    (hR : ∀ a c z₀ z₁, ‖ν (boxIndicator a c z₀ z₁)‖ ≤ R₀)
    (hrel : ∀ n, K ≤ n → ∀ z₀ z₁,
      ‖ν (boxIndicator (n - K) (n - 1) z₀ z₁) - p * ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ D) :
    ∀ n, K ≤ n → ∀ z₀ z₁, ‖ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ D := by
  have hk : ∀ k : ℕ, ∀ n, K ≤ n → ∀ z₀ z₁,
      ‖ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ max D (R₀ / (p : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => intro n _ z₀ z₁; simpa using le_max_of_le_right (hR _ _ z₀ z₁)
    | succ k ih =>
      intro n hn z₀ z₁
      rw [boxIndicator_eq_sum_fst, map_sum]
      refine lb_sum_le _ _ (le_max_of_le_left hD.le) ?_
      intro i _
      have h1 := hrel (n + 1) (by omega) (z₀ + i * (p : ℤ_[p]) ^ (n - K)) z₁
      have h2 := ih (n + 1) (by omega) (z₀ + i * (p : ℤ_[p]) ^ (n - K)) z₁
      rw [show n + 1 - K = n - K + 1 by omega] at h1 h2
      rw [Nat.add_sub_cancel] at h1
      refine (lb_step h1).trans (max_le (le_max_left _ _) ?_)
      have hp : 0 < (p : ℝ)⁻¹ := inv_pos.2 lb_p_pos
      calc (p : ℝ)⁻¹ * ‖ν (boxIndicator (n - K + 1) (n + 1) (z₀ + i * (p : ℤ_[p]) ^ (n - K)) z₁)‖
          ≤ (p : ℝ)⁻¹ * max D (R₀ / (p : ℝ) ^ k) := mul_le_mul_of_nonneg_left h2 hp.le
        _ = max ((p : ℝ)⁻¹ * D) (R₀ / (p : ℝ) ^ (k + 1)) := by
          rw [mul_max_of_nonneg _ _ hp.le, pow_succ]; congr 1; field_simp
        _ ≤ max D (R₀ / (p : ℝ) ^ (k + 1)) := by
          refine max_le_max ?_ le_rfl
          have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lb_one_lt.le
          nlinarith
  intro n hn z₀ z₁
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (R₀ / D) (lb_one_lt (p := p))
  refine (hk k n hn z₀ z₁).trans (max_le le_rfl ?_)
  rw [div_le_iff₀ (pow_pos lb_p_pos k)]
  rw [div_lt_iff₀ hD] at hk'
  linarith

theorem lb_cells (ν : Dist p (Lat p (Fin 2))) (K : ℕ) (D : ℝ) (hD : 0 < D) (hK : 1 ≤ K)
    (hbox : ∀ n, K ≤ n → ∀ z₀ z₁, ‖ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ D)
    (hrel : ∀ n, K ≤ n → ∀ z₀ z₁,
      ‖ν (boxIndicator (n - K) (n - 1) z₀ z₁) - p * ν (boxIndicator (n - K) n z₀ z₁)‖ ≤ D) :
    ∀ N z₀ z₁, ‖ν (boxIndicator N N z₀ z₁)‖ ≤ D := by
  intro N
  have hj : ∀ j c, c + j = N + K - 1 → ∀ z₀ z₁, ‖ν (boxIndicator N c z₀ z₁)‖ ≤ D := by
    intro j
    induction j with
    | zero =>
      intro c hc z₀ z₁
      have h1 := hrel (N + K) (by omega) z₀ z₁
      have h2 := hbox (N + K) (by omega) z₀ z₁
      rw [Nat.add_sub_cancel] at h1 h2
      rw [show c = N + K - 1 by omega]
      refine (lb_step h1).trans (max_le le_rfl ?_)
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lb_one_lt.le
      nlinarith [norm_nonneg (ν (boxIndicator N (N + K) z₀ z₁)), inv_pos.2 (lb_p_pos (p := p))]
    | succ j ih =>
      intro c hc z₀ z₁
      rw [boxIndicator_eq_sum_snd, map_sum]
      exact lb_sum_le _ _ hD.le (fun i _ => ih (c + 1) (by omega) _ _)
  intro z₀ z₁
  exact hj (K - 1) N (by omega) z₀ z₁

end
end AbsoluteGrothendieck.SecondMomentDistributions.BoxBound
