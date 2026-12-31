import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.PadicClosure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms.AxLemma₅
open Polynomial

variable {L K : Type} [Field L] [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {δ : ℝ}

theorem norm_coeff_le_of_roots {P : K[X]} (hP : P.Monic) (hδ : 0 ≤ δ) (h : ∀ y, P.IsRoot y → ‖y‖ ≤ δ)
    {d : ℕ} (hd : d ≤ P.natDegree) : ‖P.coeff d‖ ≤ δ ^ (P.natDegree - d) := by
  rw [coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree hd, hP.leadingCoeff, one_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine Multiset.sum_induction (‖·‖ ≤ δ ^ (P.natDegree - d)) _
    (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb))
    (by rw [norm_zero]; positivity) (Multiset.forall_mem_map_iff.2 fun s hs => ?_)
  obtain ⟨hs, hcard⟩ := Multiset.mem_powersetCard.1 hs
  lift δ to NNReal using hδ
  change nnnormHom s.prod ≤ δ ^ _
  rw [map_multiset_prod, ← hcard, ← Multiset.card_map nnnormHom]
  exact Multiset.prod_le_pow_card _ _
    (Multiset.forall_mem_map_iff.2 fun y hy => h y (isRoot_of_mem_roots (Multiset.mem_of_le hs hy)))

variable [CharZero K] [Algebra L K] [Normal L K]

theorem exists_natDegree_le {x : K} (hx : ∀ σ : K ≃ₐ[L] K, ‖σ x - x‖ ≤ δ) {m d : ℕ} (hm : m ≠ 0)
    (hn : (minpoly L x).natDegree = m + d) :
    ∃ y : K, (minpoly L y).natDegree ≤ m ∧ ‖((m + d).choose d : K)‖ * ‖x - y‖ ^ m ≤ δ ^ m := by
  set P := (minpoly L x).map (algebraMap L K) with hP
  have hmonic : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hdeg : P.natDegree = m + d := (natDegree_map _).trans hn
  have hdeg' : (hasseDeriv d P).natDegree = m := by rw [natDegree_hasseDeriv, hdeg, Nat.add_sub_cancel]
  have hmap : hasseDeriv d P = (hasseDeriv d (minpoly L x)).map (algebraMap L K) := by
    ext; simp [hP, hasseDeriv_coeff]
  obtain ⟨y, hy, hle⟩ := exists_root_norm_le (hdeg'.trans_ne hm) x
  rw [leadingCoeff, hdeg', hasseDeriv_coeff, show P.coeff (m + d) = 1 from hdeg ▸ hmonic, mul_one,
    ← taylor_coeff] at hle
  refine ⟨y, ?_, hle.trans ?_⟩
  · rw [hmap, natDegree_map] at hdeg'
    rw [hmap, IsRoot, eval_map_algebraMap] at hy
    exact hdeg' ▸ natDegree_le_of_dvd (minpoly.dvd L y hy) (ne_zero_of_natDegree_gt (n := 0) (by omega))
  · refine (norm_coeff_le_of_roots (P := taylor x P) (hmonic.comp_X_add_C x)
      ((norm_nonneg _).trans (hx 1)) (fun z hz => ?_) (by simp [hdeg])).trans_eq (by simp [hdeg])
    rw [IsRoot, taylor_eval, eval_map_algebraMap] at hz
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hz
    simpa [hσ] using hx σ

variable (p : ℕ)

def loss : ℕ → ℝ := Function.extend (p ^ ·) (fun e : ℕ => 2 * (e * 2⁻¹ ^ e)) 0

theorem loss_nonneg (n : ℕ) : 0 ≤ loss p n := by
  rw [loss, Function.extend]
  split_ifs
  · positivity
  · exact le_rfl

variable [hp : Fact p.Prime]

theorem summable_loss : Summable (loss p) := by
  rw [loss, summable_extend_zero (Nat.pow_right_injective hp.out.two_le)]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)).summable.mul_left 2

theorem one_le_rpow_loss (n : ℕ) : 1 ≤ (p : ℝ) ^ loss p n :=
  Real.one_le_rpow (Nat.one_le_cast.2 hp.out.pos) (loss_nonneg p n)

theorem exists_choose {n : ℕ} (hn : 1 < n) : ∃ m d, m ≠ 0 ∧ d ≠ 0 ∧ n = m + d ∧
    1 ≤ ‖(n.choose d : ℚ_[p])‖ * ((p : ℝ) ^ loss p n) ^ m := by
  obtain ⟨e, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.out.ne_one
  have hp₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  rcases eq_or_ne r 1 with rfl | h₁
  · rw [mul_one] at hn ⊢
    refine ⟨p ^ e - 1, 1, by omega, one_ne_zero, by omega, ?_⟩
    have h : (2 : ℝ) ^ e ≤ 2 * (p ^ e - 1 : ℕ) := by
      have := Nat.pow_le_pow_left hp.out.two_le e
      exact_mod_cast (by omega : 2 ^ e ≤ 2 * (p ^ e - 1))
    rw [Nat.choose_one_right, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, one_le_inv_mul₀ (by positivity),
      ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast, loss,
      (Nat.pow_right_injective hp.out.two_le).extend_apply]
    refine Real.rpow_le_rpow_of_exponent_le hp₁ ?_
    calc (e : ℝ) = e * 2⁻¹ ^ e * 2 ^ e := by simp
      _ ≤ e * 2⁻¹ ^ e * (2 * (p ^ e - 1 : ℕ)) := by gcongr
      _ = _ := by ring
  · have hpos := pow_pos hp.out.pos e
    have h₀ : r ≠ 0 := by rintro rfl; simp at hr
    have := lt_mul_of_one_lt_right hpos (by omega : 1 < r)
    refine ⟨p ^ e * r - p ^ e, p ^ e, by omega, by omega, by omega,
      one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ (one_le_rpow_loss p _))⟩
    have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := e) (a := r) (b := 1)
    rw [mul_one, Nat.choose_one_right] at h
    rwa [← not_lt, Padic.norm_natCast_lt_one_iff, h.dvd_iff dvd_rfl]

variable [NormedAlgebra ℚ_[p] K]

theorem exists_natDegree_lt {x : K} (hx : ∀ σ : K ≃ₐ[L] K, ‖σ x - x‖ ≤ δ) {n : ℕ} (h₁ : 1 < n)
    (hn : (minpoly L x).natDegree = n) :
    ∃ y : K, (minpoly L y).natDegree < n ∧ ‖x - y‖ ≤ (p : ℝ) ^ loss p n * δ := by
  have hδ := (norm_nonneg _).trans (hx 1)
  obtain ⟨m, d, hm, hd, rfl, h⟩ := exists_choose p h₁
  obtain ⟨y, hy, hle⟩ := exists_natDegree_le hx hm hn
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap'] at hle
  refine ⟨y, by omega, le_of_pow_le_pow_left₀ hm (by positivity) ?_⟩
  refine (le_mul_of_one_le_left (by positivity) h).trans ?_
  rw [mul_pow, mul_right_comm, mul_comm]
  gcongr

theorem exists_norm_sub_le (hiso : ∀ (σ : K ≃ₐ[L] K) x, ‖σ x‖ = ‖x‖) {x : K}
    (hx : ∀ σ : K ≃ₐ[L] K, ‖σ x - x‖ ≤ δ) :
    ∃ a : L, ‖x - algebraMap L K a‖ ≤ (p : ℝ) ^ (∑' n, loss p n) * δ := by
  have hp₁ : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  have ultra {a c : K} (b : K) {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r :=
    sub_add_sub_cancel a b c ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
  obtain ⟨n, hn⟩ := exists_gt (minpoly L x).natDegree
  suffices ∃ a : L, ‖x - algebraMap L K a‖ ≤ (p : ℝ) ^ (∑ i ∈ Finset.range n, loss p i) * δ from
    this.imp fun a ha => ha.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp₁
      ((summable_loss p).sum_le_tsum _ fun i _ => loss_nonneg p i)) ((norm_nonneg _).trans (hx 1)))
  induction n generalizing x δ with
  | zero => omega
  | succ n ih =>
    have hδ := (norm_nonneg _).trans (hx 1)
    by_cases h : x ∈ (algebraMap L K).range
    · exact h.imp fun a ha => by rw [ha, sub_self, norm_zero]; positivity
    have h₂ := (minpoly.two_le_natDegree_iff (Algebra.IsIntegral.isIntegral x)).2 h
    obtain ⟨y, hy, hxy⟩ : ∃ y : K, (minpoly L y).natDegree < n ∧ ‖x - y‖ ≤ (p : ℝ) ^ loss p n * δ := by
      rcases (Nat.le_of_lt_succ hn).lt_or_eq with hn | hn
      · exact ⟨x, hn, by rw [sub_self, norm_zero]; positivity⟩
      · exact exists_natDegree_lt p hx (by omega) hn
    obtain ⟨a, ha⟩ := ih (x := y) (fun σ => ultra (σ x) (by rwa [← map_sub, hiso, norm_sub_rev])
      (ultra x ((hx σ).trans (le_mul_of_one_le_left hδ (one_le_rpow_loss p n))) hxy)) hy
    rw [Finset.sum_range_succ, Real.rpow_add (by positivity), mul_assoc]
    exact ⟨a, ultra y (hxy.trans (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow hp₁ (Finset.sum_nonneg fun i _ => loss_nonneg p i)))) ha⟩

end MainClauses.AnabelianReciprocity.PadicSection.Forms.AxLemma₅
