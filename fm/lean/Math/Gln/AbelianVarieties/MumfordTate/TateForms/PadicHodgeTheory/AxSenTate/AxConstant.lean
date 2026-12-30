import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

section lmC102
open Polynomial

variable {p : ℕ} [Fact p.Prime]

lemma norm_galois_apply_padicAlgCl (s : Gp p) (y : PadicAlgCl p) : ‖s y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv s y).symm

lemma padicAlgCl_norm_add_le_max (a b : PadicAlgCl p) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ :=
  PadicAlgCl.isNonarchimedean p a b

lemma padicAlgCl_norm_sub_le_max₃ (a b : PadicAlgCl p) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using padicAlgCl_norm_add_le_max a (-b)

lemma norm_natCast_padicAlgCl_of_not_dvd (m : ℕ) (h : ¬ p ∣ m) : ‖(m : PadicAlgCl p)‖ = 1 := by
  have e : (m : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p]) :=
    (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) m).symm
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h)

lemma norm_prime_padicAlgCl₅ : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have e : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) :=
    (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p).symm
  rw [e, PadicAlgCl.norm_extends, Padic.norm_p]

lemma norm_coeff_prod_X_sub_C_le_pow₂ {D : ℝ} (hD : 0 ≤ D) (z : PadicAlgCl p → PadicAlgCl p) :
    ∀ (T : Finset (PadicAlgCl p)), (∀ y ∈ T, ‖z y‖ ≤ D) → ∀ k : ℕ,
      ‖(∏ y ∈ T, (X - C (z y))).coeff k‖ ≤ D ^ (T.card - k) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ k
    rcases k with _ | k
    · simp
    · simp [coeff_one]
  | @insert a T ha ih =>
    intro hz k
    have hzT : ∀ y ∈ T, ‖z y‖ ≤ D := fun y hy => hz y (Finset.mem_insert_of_mem hy)
    have hza : ‖z a‖ ≤ D := hz a (Finset.mem_insert_self a T)
    have hdeg : (∏ y ∈ T, (X - C (z y))).natDegree = T.card :=
      natDegree_finsetProd_X_sub_C_eq_card T z
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    rcases k with _ | k
    · rw [mul_coeff_zero]
      have h0 := ih hzT 0
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg,
        Nat.sub_zero] at h0 ⊢
      rw [pow_succ']
      exact mul_le_mul hza h0 (norm_nonneg _) hD
    · rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
      refine (padicAlgCl_norm_sub_le_max₃ _ _).trans (max_le ?_ ?_)
      · have h1 := ih hzT k
        have e : T.card + 1 - (k + 1) = T.card - k := by omega
        rw [e]; exact h1
      · by_cases hk : k + 1 ≤ T.card
        · rw [norm_mul]
          have h1 := ih hzT (k + 1)
          have e : T.card + 1 - (k + 1) = (T.card - (k + 1)) + 1 := by omega
          rw [e, pow_succ']
          exact mul_le_mul hza h1 (norm_nonneg _) hD
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, norm_zero]
          exact pow_nonneg hD _

lemma galois_coeff_prod_X_sub_C_of_stable (Γ : Subgroup (Gp p)) (S : Finset (PadicAlgCl p))
    (hS : ∀ s ∈ Γ, ∀ y ∈ S, s y ∈ S) (s : Gp p) (hs : s ∈ Γ) (i : ℕ) :
    s ((∏ y ∈ S, (X - C y)).coeff i) = (∏ y ∈ S, (X - C y)).coeff i := by
  classical
  have himg : S.image s = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact hS s hs w hw
    · rw [Finset.card_image_of_injective _ s.injective]
  have hmap : (∏ y ∈ S, (X - C y)).map (s : PadicAlgCl p →+* PadicAlgCl p) =
      ∏ y ∈ S, (X - C y) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, RingHom.coe_coe]
    conv_rhs => rw [← himg]
    rw [Finset.prod_image (fun a _ b _ h => s.injective h)]
  have := congrArg (fun P => Polynomial.coeff P i) hmap
  simp only [coeff_map, RingHom.coe_coe] at this
  exact this

lemma eval_galois_root_eq_zero_of_coeff_fixed (s : Gp p) (G : (PadicAlgCl p)[X]) (hG : ∀ i, s (G.coeff i) = G.coeff i)
    (β : PadicAlgCl p) (h : G.eval β = 0) : G.eval (s β) = 0 := by
  have e : s (G.eval β) = G.eval (s β) := by
    rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hG]
  rw [← e, h, map_zero]

lemma pow_card_le_norm_multiset_prod_sub (x : PadicAlgCl p) (r : ℝ) (hr : 0 ≤ r) :
    ∀ M : Multiset (PadicAlgCl p), (∀ b ∈ M, r ≤ ‖x - b‖) →
      r ^ Multiset.card M ≤ ‖(M.map (fun b => x - b)).prod‖ := by
  intro M
  induction M using Multiset.induction_on with
  | empty => intro _; simp
  | @cons a M ih =>
    intro h
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
      (pow_nonneg hr _) (norm_nonneg _)

lemma exists_root_norm_choose_mul_norm_sub_pow_le (Γ : Subgroup (Gp p)) (S : Finset (PadicAlgCl p)) (x : PadicAlgCl p)
    (hSst : ∀ s ∈ Γ, ∀ y ∈ S, s y ∈ S) {D : ℝ} (hD : 0 ≤ D) (hSc : ∀ y ∈ S, ‖y - x‖ ≤ D)
    (q : ℕ) (hq : q < S.card) :
    ∃ G : (PadicAlgCl p)[X], G ≠ 0 ∧ (∀ s ∈ Γ, ∀ i, s (G.coeff i) = G.coeff i) ∧
      G.natDegree ≤ S.card - q ∧ ∃ β, G.eval β = 0 ∧
      ‖((S.card.choose q : ℕ) : PadicAlgCl p)‖ * ‖x - β‖ ^ (S.card - q) ≤ D ^ (S.card - q) := by
  classical
  set f : (PadicAlgCl p)[X] := ∏ y ∈ S, (X - C y) with hf
  have hfm : f.Monic := monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
  have hfd : f.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S (fun y => y)
  have hffix : ∀ s ∈ Γ, ∀ i, s (f.coeff i) = f.coeff i :=
    fun s hs i => galois_coeff_prod_X_sub_C_of_stable Γ S hSst s hs i
  set G := hasseDeriv q f with hG
  have hGc : ∀ i, G.coeff i = ((i + q).choose q : PadicAlgCl p) * f.coeff (i + q) :=
    fun i => hasseDeriv_coeff q f i
  have hGfix : ∀ s ∈ Γ, ∀ i, s (G.coeff i) = G.coeff i := by
    intro s hs i
    rw [hGc, map_mul, map_natCast, hffix s hs]
  have hf1 : f.coeff S.card = 1 := by rw [← hfd]; exact hfm.coeff_natDegree
  have hGlc : G.coeff (S.card - q) = (S.card.choose q : PadicAlgCl p) := by
    rw [hGc, Nat.sub_add_cancel hq.le, hf1, mul_one]
  have hch0 : (S.card.choose q : PadicAlgCl p) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hq.le).ne'
  have hGd : G.natDegree = S.card - q := by
    apply le_antisymm
    · have := natDegree_hasseDeriv_le f q
      rw [hfd] at this
      exact this
    · exact le_natDegree_of_ne_zero (by rw [hGlc]; exact hch0)
  have hG0 : G ≠ 0 := by
    intro h; apply hch0; rw [← hGlc, h, coeff_zero]
  have hGlead : G.leadingCoeff = (S.card.choose q : PadicAlgCl p) := by
    rw [leadingCoeff, hGd, hGlc]
  have htay : taylor x f = ∏ y ∈ S, (X - C (y - x)) := by
    rw [taylor_apply, hf, prod_comp]
    refine Finset.prod_congr rfl (fun y _ => ?_)
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hevx : ‖G.eval x‖ ≤ D ^ (S.card - q) := by
    rw [hG, ← taylor_coeff, htay]
    exact norm_coeff_prod_X_sub_C_le_pow₂ hD (fun y => y - x) S hSc q
  have hcard : Multiset.card G.roots = G.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hne : G.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image G.roots.toFinset (fun b => ‖x - b‖) hne
  have hβr : G.eval β = 0 := (mem_roots hG0).mp (Multiset.mem_toFinset.mp hβ)
  refine ⟨G, hG0, hGfix, hGd.le, β, hβr, ?_⟩
  have heval : G.eval x = G.leadingCoeff * (G.roots.map (fun a => x - a)).prod := by
    conv_lhs => rw [← hprod]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_X]
  have hlow : ‖x - β‖ ^ (S.card - q) ≤ ‖(G.roots.map (fun a => x - a)).prod‖ := by
    have := pow_card_le_norm_multiset_prod_sub x ‖x - β‖ (norm_nonneg _) G.roots
      (fun b hb => hmin b (Multiset.mem_toFinset.mpr hb))
    rwa [hcard, hGd] at this
  calc ‖((S.card.choose q : ℕ) : PadicAlgCl p)‖ * ‖x - β‖ ^ (S.card - q)
      ≤ ‖((S.card.choose q : ℕ) : PadicAlgCl p)‖ * ‖(G.roots.map (fun a => x - a)).prod‖ :=
        mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
    _ = ‖G.eval x‖ := by rw [heval, norm_mul, hGlead]
    _ ≤ D ^ (S.card - q) := hevx

lemma choose_prime_pow_mul_modEq₂ (e m : ℕ) : Nat.choose (p ^ e * m) (p ^ e) ≡ m [MOD p] := by
  have hp : p.Prime := Fact.out
  induction e with
  | zero =>
    simp only [pow_zero, one_mul, Nat.choose_one_right]
    exact Nat.ModEq.refl _
  | succ e ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (e + 1) * m)
      (k := p ^ (e + 1)) (p := p)
    have h1 : p ^ (e + 1) * m % p = 0 := Nat.mod_eq_zero_of_dvd ⟨p ^ e * m, by ring⟩
    have h2 : p ^ (e + 1) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨p ^ e, by ring⟩
    have h3 : p ^ (e + 1) * m / p = p ^ e * m := by
      rw [show p ^ (e + 1) * m = p * (p ^ e * m) by ring]
      exact Nat.mul_div_cancel_left _ hp.pos
    have h4 : p ^ (e + 1) / p = p ^ e := by
      rw [show p ^ (e + 1) = p * p ^ e by ring]
      exact Nat.mul_div_cancel_left _ hp.pos
    rw [h1, h2, h3, h4, Nat.choose_self, one_mul] at h
    exact h.trans ih

lemma norm_choose_prime_pow_mul_eq_one₂ (e m : ℕ) (h : ¬ p ∣ m) :
    ‖(((p ^ e * m).choose (p ^ e) : ℕ) : PadicAlgCl p)‖ = 1 := by
  apply norm_natCast_padicAlgCl_of_not_dvd
  intro hd
  apply h
  have := choose_prime_pow_mul_modEq₂ (p := p) e m
  rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
  unfold Nat.ModEq at this
  omega

lemma not_dvd_choose_prime_pow_sub_one : ∀ s j : ℕ, j < p ^ s → ¬ p ∣ Nat.choose (p ^ s - 1) j := by
  have hp : p.Prime := Fact.out
  have hp0 := hp.pos
  intro s
  induction s with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    rw [Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ s ih =>
    intro j hj
    have hpos : 0 < p ^ s := pow_pos hp.pos s
    have e1 : p ^ (s + 1) - 1 = (p - 1) + p * (p ^ s - 1) := by
      obtain ⟨u, hu⟩ : ∃ u, p ^ s = u + 1 := ⟨p ^ s - 1, by omega⟩
      rw [pow_succ, hu, Nat.add_sub_cancel]
      have : (u + 1) * p = p * u + p := by ring
      rw [this]
      omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p ^ (s + 1) - 1)
      (k := j) (p := p)
    have hmod : (p ^ (s + 1) - 1) % p = p - 1 := by
      rw [e1, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : (p ^ (s + 1) - 1) / p = p ^ s - 1 := by
      rw [e1, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hmod, hdiv] at h
    have hA : ¬ p ∣ Nat.choose (p - 1) (j % p) := by
      intro hd
      have hle : j % p ≤ p - 1 := by have := Nat.mod_lt j hp.pos; omega
      have hf := Nat.choose_mul_factorial_mul_factorial hle
      have h2 : p ∣ (p - 1).factorial := by
        rw [← hf]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      rw [hp.dvd_factorial] at h2
      omega
    have hB : ¬ p ∣ Nat.choose (p ^ s - 1) (j / p) := by
      apply ih
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      rw [pow_succ] at hj
      exact hj
    intro hd
    have hprod : ¬ p ∣ Nat.choose (p - 1) (j % p) * Nat.choose (p ^ s - 1) (j / p) := by
      rw [hp.dvd_mul]; tauto
    apply hprod
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    unfold Nat.ModEq at h
    omega

lemma norm_choose_prime_pow_succ (r : ℕ) :
    ‖(((p ^ (r + 1)).choose (p ^ r) : ℕ) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ r := pow_pos hp.pos r
  have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
  have hid : (p ^ (r + 1)).choose (p ^ r) = p * (p ^ (r + 1) - 1).choose (p ^ r - 1) := by
    have h := Nat.add_one_mul_choose_eq (p ^ (r + 1) - 1) (p ^ r - 1)
    have e1 : p ^ (r + 1) - 1 + 1 = p ^ (r + 1) := by omega
    have e2 : p ^ r - 1 + 1 = p ^ r := by omega
    rw [e1, e2] at h
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [← h]
    ring
  rw [hid, Nat.cast_mul, norm_mul, norm_prime_padicAlgCl₅,
    norm_natCast_padicAlgCl_of_not_dvd _ (not_dvd_choose_prime_pow_sub_one (r + 1) (p ^ r - 1) (by omega)), mul_one]

noncomputable def axConstantExponent (p m : ℕ) : ℝ := 2 - 2 / 2 ^ Nat.log p m

lemma axConstantExponent_nonneg (m : ℕ) : 0 ≤ axConstantExponent p m := by
  unfold axConstantExponent
  have h1 : (1 : ℝ) ≤ 2 ^ Nat.log p m := one_le_pow₀ (by norm_num)
  have h2 : 2 / (2 : ℝ) ^ Nat.log p m ≤ 2 := div_le_self (by norm_num) h1
  linarith

lemma axConstantExponent_le_two (m : ℕ) : axConstantExponent p m ≤ 2 := by
  unfold axConstantExponent
  have : 0 ≤ 2 / (2 : ℝ) ^ Nat.log p m := by positivity
  linarith

lemma axConstantExponent_mono {a b : ℕ} (h : a ≤ b) : axConstantExponent p a ≤ axConstantExponent p b := by
  unfold axConstantExponent
  have h1 : Nat.log p a ≤ Nat.log p b := Nat.log_mono_right h
  have h2 : (2 : ℝ) ^ Nat.log p a ≤ 2 ^ Nat.log p b := pow_le_pow_right₀ (by norm_num) h1
  have h3 : 2 / (2 : ℝ) ^ Nat.log p b ≤ 2 / 2 ^ Nat.log p a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  linarith

lemma axConstantExponent_add_inv_le (r : ℕ) :
    axConstantExponent p (p ^ (r + 1) - p ^ r) + ((p ^ (r + 1) - p ^ r : ℕ) : ℝ)⁻¹ ≤
      axConstantExponent p (p ^ (r + 1)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < p ^ r := pow_pos hp.pos r
  have hlt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
  have hk0 : p ^ (r + 1) - p ^ r ≠ 0 := by omega
  have hlog : Nat.log p (p ^ (r + 1) - p ^ r) ≤ r :=
    Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hk0 (show p ^ (r + 1) - p ^ r < p ^ (r + 1) by omega))
  have hlog2 : Nat.log p (p ^ (r + 1)) = r + 1 := Nat.log_pow hp.one_lt _
  unfold axConstantExponent
  rw [hlog2]
  have hA : 2 / (2 : ℝ) ^ r ≤ 2 / 2 ^ Nat.log p (p ^ (r + 1) - p ^ r) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) hlog)
  have hk : (2 : ℝ) ^ r ≤ ((p ^ (r + 1) - p ^ r : ℕ) : ℝ) := by
    have : 2 ^ r ≤ p ^ (r + 1) - p ^ r := by
      have h1 : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp2 r
      have h2 : p ^ (r + 1) = p ^ r * p := pow_succ p r
      have h3 : p ^ r * 2 ≤ p ^ r * p := Nat.mul_le_mul_left _ hp2
      omega
    exact_mod_cast this
  have hB : ((p ^ (r + 1) - p ^ r : ℕ) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ r)⁻¹ := inv_anti₀ (by positivity) hk
  have hC : 2 / (2 : ℝ) ^ (r + 1) = ((2 : ℝ) ^ r)⁻¹ := by
    rw [pow_succ]; field_simp
  have hD : 2 / (2 : ℝ) ^ r = 2 * ((2 : ℝ) ^ r)⁻¹ := by ring
  linarith
end lmC102

end MumfordTateTateForms
