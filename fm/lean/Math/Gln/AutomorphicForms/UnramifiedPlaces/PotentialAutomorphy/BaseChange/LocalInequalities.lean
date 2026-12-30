import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Complex
open scoped Classical ComplexConjugate

namespace UnramifiedPlaces.PotentialAutomorphy.CuspidalSystemBaseChange

theorem exists_eps {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : ∃ ε > (0 : ℝ), a * ε ≤ 1 / 8 ∧ b * ε ≤ 1 / 8 ∧ c * ε ≤ 1 / 8 := by
  have p : 0 < 8 * (1 + a + b + c) := by positivity
  refine ⟨1 / (8 * (1 + a + b + c)), by positivity, ?_, ?_, ?_⟩
  all_goals rw [mul_one_div, div_le_iff₀ p]; linarith

theorem fibre_norm {ι : Type} (T : Finset ι) (p : ι → Prop) {N : ℕ} (hN : T.card ≤ N) {φ : ι → ℂ} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ v ∈ T, ‖φ v‖ ≤ C) :
    ‖∑ v ∈ T, if p v then φ v else 0‖ ≤ N * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun v hv => ?_).trans ?_)
  · split_ifs
    exacts [h v hv, by rw [norm_zero]; exact C0]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) C0

theorem fibre_le {ι : Type} (T : Finset ι) (p : ι → Prop) {N : ℕ} (hN : T.card ≤ N) {F G : ι → ℂ} {ψ : ι → ℝ} {C : ℝ} (C0 : 0 ≤ C) (good : Prop)
    (p0 : ∀ v, 0 ≤ ψ v) (h1 : ∀ v ∈ T, p v → (F v).re ≤ (G v).re + C ∧ (good → (F v).re ≤ (G v).re)) (h2 : ¬ good → ∃ v ∈ T, p v ∧ 1 ≤ ψ v) :
    (∑ v ∈ T, if p v then F v else 0).re ≤ ((∑ v ∈ T, if p v then G v else 0) + ((N * C : ℝ) : ℂ) * ∑ v ∈ T, if p v then (ψ v : ℂ) else 0).re := by
  have nn : ∀ v ∈ T, 0 ≤ (if p v then (ψ v : ℂ) else 0).re := fun v _ => by
    split_ifs
    · exact p0 v
    · exact le_rfl
  have NC : (0 : ℝ) ≤ N * C := by positivity
  rw [add_re, re_ofReal_mul, re_sum, re_sum, re_sum]
  by_cases g : good
  · refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun v hv => ?_) (mul_nonneg NC (Finset.sum_nonneg nn))
    split_ifs with h
    exacts [(h1 v hv h).2 g, le_rfl]
  · obtain ⟨u, hu, pu, u1⟩ := h2 g
    have s := Finset.single_le_sum nn hu
    rw [if_pos pu, ofReal_re] at s
    have t : ∑ v ∈ T, (if p v then F v else 0).re ≤ ∑ v ∈ T, ((if p v then G v else 0).re + C) := Finset.sum_le_sum fun v hv => by
      split_ifs with h
      exacts [(h1 v hv h).1, le_add_of_nonneg_right C0]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at t
    have c : (T.card : ℝ) * C ≤ N * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) C0
    have d := mul_le_mul_of_nonneg_left (u1.trans s) NC
    linarith

theorem re_sq (x : ℂ) : (x * conj x).re = ‖x‖ ^ 2 := by rw [mul_conj, ofReal_re, normSq_eq_norm_sq]

theorem sq_le_add {x : ℂ} (y : ℂ) {n : ℝ} (h : ‖x‖ ≤ n) : (x * conj x).re ≤ (y * conj y).re + n ^ 2 := by
  rw [re_sq, re_sq]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [sq_nonneg ‖y‖]

theorem sq_le_mix {x y : ℂ} {n : ℝ} (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) : (y * conj y).re ≤ (x * conj y).re + 2 * n ^ 2 := by
  have a := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have b : ‖x * conj y‖ ≤ n * n := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have c := (abs_le.1 ((abs_re_le_norm _).trans b)).1
  rw [re_sq]
  linarith

theorem mix_le (τ : ℂ) {a x : ℂ} {g : ℕ} {D : ℝ} (h : ‖a - g * x‖ ≤ D) :
    (τ * conj a).re ≤ ((g : ℂ) * (τ * conj x) + (1 / 2 : ℂ) * (τ * conj τ)).re + D ^ 2 / 2 := by
  have e : τ * conj a = (g : ℂ) * (τ * conj x) + τ * conj (a - g * x) := by
    simp only [map_sub, map_mul, map_natCast]
    ring
  have b : ‖τ * conj (a - g * x)‖ ≤ ‖τ‖ * D := by
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have c := (re_le_norm _).trans b
  have d : ((1 / 2 : ℂ) * (τ * conj τ)).re = 1 / 2 * ‖τ‖ ^ 2 := by
    rw [← re_sq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
  rw [e, add_re, add_re, d]
  nlinarith [sq_nonneg (‖τ‖ - D)]

theorem sum_sub_le {ι : Type} [Fintype ι] {f : ι → ℂ} {x : ℂ} {n : ℝ} {N : ℕ} (hN : Fintype.card ι ≤ N) (hf : ∀ i, ‖f i‖ ≤ n) (hx : ‖x‖ ≤ n) :
    ‖∑ i, f i - (Fintype.card ι : ℕ) * x‖ ≤ 2 * N * n := by
  have n0 := (norm_nonneg _).trans hx
  have c : (Fintype.card ι : ℝ) * n ≤ N * n := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) n0
  have a : ‖∑ i, f i‖ ≤ Fintype.card ι * n := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ n fun i _ => hf i).trans_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
  have b : ‖((Fintype.card ι : ℕ) : ℂ) * x‖ ≤ Fintype.card ι * n := by
    rw [norm_mul, norm_natCast]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  linarith [norm_sub_le (∑ i, f i) (((Fintype.card ι : ℕ) : ℂ) * x)]

theorem sum_sub_zero {ι : Type} [Fintype ι] {f : ι → ℂ} {x : ℂ} (hf : ∀ i, f i = x) : ‖∑ i, f i - (Fintype.card ι : ℕ) * x‖ ≤ 0 := by
  simp [hf]

theorem exists_large {r : ℕ} {a : Fin r → ℂ} {ε B : ℝ} (e0 : 0 < ε) (hr : (r : ℝ) ≤ B) (hB : B * ε ≤ 1 / 8) (h : 3 / 4 ≤ (∑ t, a t).re) : ∃ t, ε ≤ (a t).re := by
  by_contra! c
  have s := Finset.sum_le_card_nsmul Finset.univ (fun t => (a t).re) ε fun t _ => (c t).le
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at s
  rw [re_sum] at h
  have := mul_le_mul_of_nonneg_right hr e0.le
  linarith

theorem exists_list (a : Multiset ℂ) : ∃ (n : ℕ) (α : Fin n → ℂ), Finset.univ.val.map α = a := by
  induction a using Quotient.inductionOn with
  | h l => exact ⟨l.length, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

theorem exists_lift (g : ℂ → ℂ) : ∀ (n : ℕ) (α : Fin n → ℂ) (a : Multiset ℂ), Finset.univ.val.map α = a.map g →
    ∃ β : Fin n → ℂ, Finset.univ.val.map β = a ∧ ∀ i, g (β i) = α i := by
  intro n
  induction n with
  | zero =>
    intro α a h
    have : a = 0 := Multiset.map_eq_zero.1 (h.symm.trans (by simp))
    exact ⟨α, by simp [this], fun i => i.elim0⟩
  | succ n ih =>
    intro α a h
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, ← Fin.univ_val_map] at h
    have m : α 0 ∈ a.map g := h ▸ Multiset.mem_cons_self _ _
    obtain ⟨y, hy, ey⟩ := Multiset.mem_map.1 m
    obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, ey] at h
    obtain ⟨β, h1, h2⟩ := ih _ b ((Multiset.cons_inj_right _).1 h)
    refine ⟨Fin.cons y β, ?_, fun i => Fin.cases (by simpa using ey) (fun j => by simpa using h2 j) i⟩
    rw [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe, ← Fin.univ_val_map]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← h1]

theorem gen_mono {h h' : ℕ} {a : Multiset ℂ} (g : Gen h a) (le : h' ≤ h) : Gen h' a :=
  fun n α e κ h0 h1 h2 => g n α e κ h0 h1 fun i => (h2 i).trans (by exact_mod_cast le)

theorem gen_pow {h f : ℕ} {a : Multiset ℂ} (f0 : 0 < f) (g : Gen (f * h) a) : Gen h (a.map (· ^ f)) := by
  intro n α e κ h0 h1 h2 h3
  obtain ⟨β, b1, b2⟩ := exists_lift _ n α a e
  have f1 : (f : ℤ) ≠ 0 := by exact_mod_cast f0.ne'
  refine g n β b1 (fun i => f * κ i) (fun z => h0 (funext fun i => (mul_eq_zero.1 (congrFun z i)).resolve_left f1)) ?_ (fun i => ?_) ?_
  · rw [← Finset.mul_sum, h1, mul_zero]
  · rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (h2 i) (Nat.cast_nonneg _)
  · rw [← h3]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_mul, zpow_natCast]
    exact congrArg (· ^ κ i) (b2 i)

theorem gen_neg {a : Multiset ℂ} (g : Gen 2 a) {z : ℂ} (z0 : z ≠ 0) (h1 : z ∈ a) (h2 : -z ∈ a) : False := by
  obtain ⟨n, α, rfl⟩ := exists_list a
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 h2
  have ne : i ≠ j := by
    rintro rfl
    exact z0 (self_eq_neg.1 (hi.symm.trans hj))
  refine g n α rfl (fun l => if l = i then 2 else if l = j then -2 else 0) (fun z => ?_) ?_ (fun l => ?_) ?_
  · simpa using congrFun z i
  · rw [Finset.sum_eq_add i j ne (fun l _ hl => by simp [hl.1, hl.2]) (by simp) (by simp)]
    simp [ne.symm]
  · split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul i j ne (fun l _ hl => by simp [hl.1, hl.2]) (by simp) (by simp)]
    simp only [ne.symm, if_true, if_false, hi, hj, zpow_neg]
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast, neg_sq]
    exact mul_inv_cancel₀ (pow_ne_zero 2 z0)

theorem prod_pow (a : Multiset ℂ) (f : ℕ) : ({(a.map (· ^ f)).prod} : Multiset ℂ) = ({a.prod} : Multiset ℂ).map (· ^ f) := by
  rw [Multiset.map_singleton, Multiset.prod_map_pow (f := fun x => x), Multiset.map_id']

theorem third_zero {a d b : Multiset ℂ} {m : ℕ} (e : b = a + (a + d)) (hm : m ≤ 2) (h : (b.map (· ^ 0)).sum = (m : ℂ) * (a.map (· ^ 0)).sum) : b = a + a := by
  have h1 : (b.card : ℂ) = m * a.card := by simpa using h
  have h2 : b.card = m * a.card := by exact_mod_cast h1
  have h3 := Nat.mul_le_mul_right a.card hm
  rw [← h2, e, Multiset.card_add, Multiset.card_add] at h3
  rw [e, Multiset.card_eq_zero.1 (show d.card = 0 by omega), add_zero]

theorem norm_le {k m N : ℕ} (h1 : k ^ 2 ≤ m) (h2 : m ≤ N * k) : m ≤ N ^ 2 := by
  have : k ≤ N := by
    by_contra! c
    nlinarith
  nlinarith

theorem cs_value (k m : ℕ) : ((m : ℂ) - conj (k : ℂ) * conj (k : ℂ) - ((k : ℂ) * k - k * (conj (k : ℂ) * 1))).re = (m : ℝ) - k ^ 2 := by
  have e : (m : ℂ) - conj (k : ℂ) * conj (k : ℂ) - ((k : ℂ) * k - k * (conj (k : ℂ) * 1)) = (((m : ℝ) - k ^ 2 : ℝ) : ℂ) := by
    simp only [map_natCast]
    push_cast
    ring
  rw [e, ofReal_re]

end UnramifiedPlaces.PotentialAutomorphy.CuspidalSystemBaseChange
