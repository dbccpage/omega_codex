import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.HeckeOperators.WeightsGrowth
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.DirichletMeans.HalaszMontgomery

open Filter
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
namespace SphericalWhittakerWeights
variable {r n : ℕ}

lemma Supp.hUp {u : WeightFunction₂ r} (hu : Supp 1 u) (j : ℕ) : Supp 1 (hUp j u) := by
  intro l k hk
  refine Finset.sum_eq_zero fun δ _ => ?_
  rw [hu _ k (by simp only [Pi.add_apply]; omega), ite_self]
lemma Supp.chain {u : WeightFunction₂ r} (hu : Supp 1 u) (c : ℕ → ℂ) (i : ℕ) : ∀ e, Supp 1 (chain c i e u) := by
  induction i with
  | zero =>
    intro e l k hk
    by_cases h : e = 0
    · simp only [CuspFormRigidity.chain, ite_eq_left h, hu l k hk]
    · simp only [CuspFormRigidity.chain, ite_eq_right h, Pi.zero_apply]
  | succ i ih =>
    intro e l k hk
    simp only [CuspFormRigidity.chain, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_eq_zero fun j _ => by rw [(ih _).hUp j l k hk, smul_zero]

def ln (n : ℕ) (m : ℤ) : Fin (n + 1) → ℤ := Pi.single (Fin.last n) m
lemma ln_apply_last (m : ℤ) : ln n m (Fin.last n) = m := by simp [ln]
lemma lastWeight_apply_of_ne (m : ℤ) {i : Fin (n + 1)} (h : i ≠ Fin.last n) : ln n m i = 0 := by simp [ln, h]
lemma lineWeight_nonpos {m : ℤ} (h : m ≤ 0) (i : Fin (n + 1)) : ln n m i ≤ 0 := by
  by_cases e : i = Fin.last n
  · rw [e, ln_apply_last]; exact h
  · rw [lastWeight_apply_of_ne _ e]
lemma lastWeight_add_single (m k : ℤ) : ln n m + Pi.single (Fin.last n) k = ln n (m + k) := by simp [ln, Pi.single_add]
lemma lastWeight_zero : ln n 0 = 0 := by simp [ln]
lemma antitone_ln_of_nonpos {m : ℤ} (h : m ≤ 0) : Antitone (ln n m) :=
  Fin.antitone_iff_succ_le.2 fun k => by rw [lastWeight_apply_of_ne _ (Fin.castSucc_lt_last k).ne]; exact lineWeight_nonpos h _
lemma sum_ln_eq (m : ℤ) : ∑ i, ln n m i = m := by simp [ln]

lemma hUp_lastWeight {u : WeightFunction₂ (n + 1)} (hu : Supp 1 u) (k : ℕ) (m : ℤ) : hUp k u (ln n m) = u (ln n (m + k)) := by
  rw [hUp, Finset.sum_eq_single (Pi.single (Fin.last n) k)]
  · rw [cast_single, lastWeight_add_single]
    by_cases h : m + k ≤ 0
    · refine ite_eq_left ⟨fun i => ?_, fun i i' hi => ?_⟩
      · by_cases e : i = Fin.last n
        · rw [e, ln_apply_last, ln_apply_last]; exact le_add_of_nonneg_right (Int.natCast_nonneg k)
        · rw [lastWeight_apply_of_ne _ e, lastWeight_apply_of_ne _ e]
      · rw [lastWeight_apply_of_ne _ (hi.trans_le (Fin.le_last _)).ne]; exact lineWeight_nonpos h _
    · rw [hu _ (Fin.last n) (by rw [ln_apply_last]; omega), ite_self]
  · intro δ h hne
    obtain ⟨i, hi⟩ := not_forall.1 fun h0 => hne (eq_single h (Fin.last n) h0)
    obtain ⟨h1, h2⟩ := Classical.not_imp.1 hi
    rw [hu _ i (by simp only [Pi.add_apply, lastWeight_apply_of_ne _ h1]; omega), ite_self]
  · exact fun h => absurd (single_mem _ _) h

lemma hDn_at_zero (j : ℕ) (u : WeightFunction₂ (n + 1)) : hDn j u 0 = u (ln n (-j)) := by
  rw [hDn, Finset.sum_eq_single (Pi.single (Fin.last n) j)]
  · have e : (0 : Fin (n + 1) → ℤ) - Pi.single (Fin.last n) (j : ℤ) = ln n (-j) := by simp [ln, Pi.single_neg]
    rw [cast_single, e]
    refine ite_eq_left ⟨lineWeight_nonpos (by omega), fun i i' hi => ?_⟩
    rw [lastWeight_apply_of_ne _ (hi.trans_le (Fin.le_last _)).ne]; exact le_rfl
  · intro δ h hne
    refine ite_eq_right fun hs => hne (eq_single h _ fun i hi => ?_)
    have := hs.2 i (Fin.last n) (Fin.lt_last_iff_ne_last.2 hi)
    simpa using this
  · exact fun h => absurd (single_mem _ _) h

def hs (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, e => if e = 0 then 1 else 0
  | i + 1, e => ∑ j ∈ Finset.range (e + 1), c i ^ j * hs c i (e - j)

lemma chain_lastWeight {u : WeightFunction₂ (n + 1)} (hu : Supp 1 u) (c : ℕ → ℂ) (i : ℕ) : ∀ (e : ℕ) (m : ℤ), chain c i e u (ln n m) = hs c i e * u (ln n (m + e)) := by
  induction i with
  | zero => intro e m; by_cases h : e = 0 <;> simp [chain, hs, h]
  | succ i ih =>
    intro e m
    simp only [chain, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [hUp_lastWeight (hu.chain c i _), ih, mul_assoc, show m + j + (e - j : ℕ) = m + e by omega]

lemma step_lastWeight {u : WeightFunction₂ (n + 1)} (hu : Supp 1 u) (x : ℂ) {m : ℤ} (h : m ≤ 0) : step 1 x u (ln n m) = u (ln n m) - x * u (ln n (m + 1)) := by
  have ha := antitone_ln_of_nonpos (n := n) h
  simp only [step, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', eOp_zero _ _ ha, zero_add, eOp_one _ _ ha, Finset.sum_eq_single (Fin.last n), lastWeight_add_single,
    Finset.sum_eq_zero]
  · simp only [smul_eq_mul]; ring
  · intro i _
    simp only [eOp, ite_eq_left ha]
    rw [Finset.sum_eq_zero, smul_zero]
    intro I hI
    obtain ⟨k, hk, hk2⟩ := Finset.exists_mem_ne (s := I) (by rw [(Finset.mem_powersetCard.1 hI).2]; omega) (Fin.last n)
    exact hu _ k (by simp [hk, lastWeight_apply_of_ne _ hk2])
  · intro i _ hi
    exact hu _ i (by simp [lastWeight_apply_of_ne _ hi])
  · simp

def ser (L : List ℂ) : PowerSeries ℂ := (L.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod
lemma ser_cons (x : ℂ) (L : List ℂ) : ser (x :: L) = ser L - PowerSeries.C x * (PowerSeries.X * ser L) := by
  simp only [ser, List.map_cons, List.prod_cons]; ring
lemma supp_single (x : ℂ) : Supp 1 (Pi.single 0 x : WeightFunction₂ r) := fun l i hi => Pi.single_eq_of_ne (by rintro rfl; simp at hi) _
lemma dom_single (x : ℂ) : Dom (Pi.single 0 x : WeightFunction₂ r) := fun l hl => Pi.single_eq_of_ne (by rintro rfl; exact hl antitone_const) _

lemma ePol_lastWeight_eq_coeff (x : ℂ) (L : List ℂ) : ∀ m : ℕ, ePol 1 L (Pi.single 0 x : WeightFunction₂ (n + 1)) (ln n (-m)) = PowerSeries.coeff m (ser L) * x := by
  induction L with
  | nil =>
    intro m
    rw [ePol_nil]
    cases m with
    | zero => simp [ser, lastWeight_zero]
    | succ m =>
      rw [Pi.single_eq_of_ne]
      · simp [ser, PowerSeries.coeff_one]
      · intro h
        have := congrFun h (Fin.last n)
        rw [ln_apply_last, Pi.zero_apply] at this; omega
  | cons z L ih =>
    intro m
    have hu := (supp_single (r := n + 1) x).ePol L
    rw [ePol_cons, step_lastWeight hu _ (by omega), ih, ser_cons, map_sub, PowerSeries.coeff_C_mul]
    cases m with
    | zero => rw [hu _ (Fin.last n) (by rw [ln_apply_last]; omega), PowerSeries.coeff_zero_X_mul]; ring
    | succ m => rw [show (-((m + 1 : ℕ) : ℤ) + 1) = -(m : ℤ) by omega, ih, PowerSeries.coeff_succ_X_mul]; ring

lemma ser_bd (L : List ℂ) (hL : ∀ z ∈ L, ‖z‖ = 1) : ∀ m, ‖PowerSeries.coeff m (ser L)‖ ≤ 2 ^ L.length := by
  induction L with
  | nil => intro m; by_cases h : m = 0 <;> simp [ser, PowerSeries.coeff_one, h]
  | cons z L ih =>
    intro m
    have h := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have h1 : ‖PowerSeries.coeff m (PowerSeries.X * ser L)‖ ≤ 2 ^ L.length := by
      cases m with
      | zero => rw [PowerSeries.coeff_zero_X_mul, norm_zero]; positivity
      | succ m => rw [PowerSeries.coeff_succ_X_mul]; exact h m
    rw [ser_cons, map_sub, PowerSeries.coeff_C_mul, List.length_cons, pow_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hL z List.mem_cons_self]
    linarith [h m]

lemma hs_bd {c : ℕ → ℂ} (hc : ∀ i, ‖c i‖ = 1) (i : ℕ) : ∀ e, ‖hs c i e‖ ≤ (2 ^ i) ^ e := by
  induction i with
  | zero => intro e; by_cases h : e = 0 <;> simp [hs, h]
  | succ i ih =>
    intro e
    rw [hs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (((2 : ℝ) ^ i) ^ e) fun j _ => ?_).trans ?_)
    · rw [norm_mul, norm_pow, hc, one_pow, one_mul]
      exact (ih _).trans (pow_le_pow_right₀ (one_le_pow₀ one_le_two) (Nat.sub_le _ _))
    · rw [nsmul_eq_mul, Finset.card_range, pow_succ' 2 i, mul_pow]
      exact mul_le_mul_of_nonneg_right (succ_le_two_pow e) (by positivity)

lemma hs_ser (c : ℕ → ℂ) (i : ℕ) :
    PowerSeries.mk (hs c i) * (((Multiset.range i).map c).map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = 1 := by
  induction i with
  | zero => ext m; simp [hs, PowerSeries.coeff_one]
  | succ i ih =>
    have e1 : PowerSeries.mk (hs c (i + 1)) = PowerSeries.mk (fun j => c i ^ j) * PowerSeries.mk (hs c i) := by
      ext m
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [PowerSeries.coeff_mk, hs]
    have e2 : PowerSeries.mk (fun j => c i ^ j) * (1 - PowerSeries.C (c i) * PowerSeries.X) = 1 := by
      ext m
      rw [mul_sub, mul_one, ← mul_assoc, map_sub]
      cases m with
      | zero => simp
      | succ m => simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, pow_succ]
    rw [e1, Multiset.range_succ, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, mul_mul_mul_comm, e2, ih, one_mul]

lemma pow_near {Y : ℂ} {η : ℝ} (h : ‖Y - 1‖ ≤ η) (h1 : η ≤ 1) (e : ℕ) : ‖Y ^ e - 1‖ ≤ 3 ^ e * η := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans h
  have hY : ‖Y‖ ≤ 2 := by
    have := norm_add_le (Y - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  induction e with
  | zero => simpa using h0
  | succ e ih =>
    rw [show Y ^ (e + 1) - 1 = Y * (Y ^ e - 1) + (Y - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖Y * (Y ^ e - 1)‖ ≤ 2 * (3 ^ e * η) := by rw [norm_mul]; gcongr
    have h3 : η ≤ 3 ^ e * η := le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num))
    rw [pow_succ]; linarith

lemma exp_small (D : ℝ) (hD : 0 ≤ D) (r : ℕ) : ∃ C : ℕ, ∀ j : ℕ, 1 ≤ j → ∀ k ≤ j + r + 1, Real.exp (-(C * j)) * D ^ k ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge D
  refine ⟨N * (r + 2), fun j hj k hk => ?_⟩
  have h1 : D ^ k ≤ Real.exp (k * N) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hD (by linarith [Real.add_one_le_exp (N : ℝ)]) k
  have h2 : k * N ≤ N * (r + 2) * j := by
    rw [mul_comm k, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have h3 : (k : ℝ) * N ≤ (N * (r + 2) : ℕ) * j := by exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]; linarith

lemma near {h A : ℕ → ℂ} {M ρ γ ε : ℝ} (hM : 1 ≤ M) (hρ : 1 ≤ ρ) (hγ : 0 < γ) (hε : 0 ≤ ε) (hh : ∀ e, ‖h e‖ ≤ M ^ e) (hA : ∀ e, ‖A e‖ ≤ M) (j : ℕ)
    (hg : γ ^ (j + 1) ≤ ‖∑ e ∈ Finset.range (j + 1), h e * A (j - e)‖) (h1 : ε * ρ ^ 2 ≤ 1) (h2 : ε * (2 * ρ ^ 2 * (6 * M) / γ) ^ (j + 1) ≤ 1)
    {Y : ℂ} (hY : ‖Y - 1‖ ≤ ε * ρ ^ 2) : ε * ρ ^ j ≤ ‖∑ e ∈ Finset.range (j + 1), h e * A (j - e) * Y ^ e‖ := by
  have h3 : ‖∑ e ∈ Finset.range (j + 1), h e * A (j - e) * Y ^ e - ∑ e ∈ Finset.range (j + 1), h e * A (j - e)‖ ≤ (6 * M) ^ (j + 1) * (ε * ρ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M ^ j * M * (3 ^ j * (ε * ρ ^ 2))) fun e he => ?_).trans ?_)
    · have he' : e ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
      rw [← mul_sub_one, norm_mul, norm_mul]
      have a1 := (hh e).trans (pow_le_pow_right₀ hM he')
      have a2 := hA (j - e)
      have a3 := (pow_near hY h1 e).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he') (by positivity))
      gcongr
    · rw [nsmul_eq_mul, Finset.card_range]
      refine (mul_le_mul_of_nonneg_right (succ_le_two_pow j) (by positivity)).trans ?_
      have : (6 * M) ^ (j + 1) * (ε * ρ ^ 2) = 6 * (2 ^ j * (M ^ j * M * (3 ^ j * (ε * ρ ^ 2)))) := by
        rw [show (6 : ℝ) * M = 2 * 3 * M by ring, mul_pow, mul_pow]; ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [div_pow, ← mul_div_assoc, div_le_one (by positivity), mul_pow] at h2
  have hρ2 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ two_ne_zero
  have h4 : 2 * ρ ^ 2 ≤ (2 * ρ ^ 2) ^ (j + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero j)
  have h5 : ρ ^ j * 2 ≤ (2 * ρ ^ 2) ^ (j + 1) := by
    rw [pow_succ (2 * ρ ^ 2) j]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) j) (by linarith) (by norm_num) (by positivity)
  have h6 : 1 ≤ (6 * M) ^ (j + 1) := one_le_pow₀ (by linarith)
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (zero_le_one.trans h6)) hε
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul h5 h6 zero_le_one (by positivity)) hε
  have h9 := norm_sub_norm_le (∑ e ∈ Finset.range (j + 1), h e * A (j - e)) (∑ e ∈ Finset.range (j + 1), h e * A (j - e) * Y ^ e)
  rw [norm_sub_rev] at h9
  linarith

lemma map_div (ρ : ℂ) (a : List ℂ) : (a.map fun z => conj z / ρ) = (a.map conj).map fun z => z / ρ ^ (1 : ℤ) := by
  simp [List.map_map, Function.comp_def]

lemma main_val {ρ : ℝ} (hρ : ρ ≠ 0) {a : List ℂ} (ha : a.length = n + 1 + 1) (c : ℕ → ℂ) {s : WeightFunction₂ (n + 1 + 1)} (h : Schur a s) (i j e : ℕ) :
    chain c i e (hDn j (ePol (-1) (a.map fun z => z / ρ) (ePol 1 (a.map fun z => conj z / ρ) (first ρ s)))) 0 =
      (if e ≤ j then hs c i e * PowerSeries.coeff (j - e) (ser (a.map conj)) / (ρ : ℂ) ^ (j - e) else 0) * s 0 := by
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hd : Dom (first ρ s) := fun l hl => by rw [first_eq, tw, fst_dom h.1 l hl, zero_mul]
  obtain ⟨x, hx⟩ := rep_chain (n := n) c i e
  have hu := (supp_single (r := n + 1) (s 0)).ePol (a.map fun z => conj z / ρ)
  rw [(rep_ePol (Or.inr rfl) _).comm (rep_ePol (Or.inl rfl) _) hd, normal_first hρ ha h, hx.comm (rep_dn j) ((dom_single _).ePol _ _),
    hDn_at_zero, chain_lastWeight hu]
  split_ifs with he
  · rw [map_div, ← tw_single ρ, ePol_tw h0, tw, sum_ln_eq, show (-j + e : ℤ) = -((j - e : ℕ) : ℤ) by omega, ePol_lastWeight_eq_coeff, zpow_neg, zpow_natCast]
    ring
  · rw [hu _ (Fin.last n) (by rw [ln_apply_last]; omega), mul_zero, zero_mul]

end SphericalWhittakerWeights
open SphericalWhittakerWeights

theorem s_wUnram : St_wUnram := unram

theorem s_wNormal : St_wNormal := by
  intro r hr ρ hρ a ha hu s hs
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ρ ≠ 0)
  rw [map_div, second_eq, ePol_tw h0, normal_snd ha hu hs, tw_single]

theorem s_wMain : St_wMain := by
  intro r hr ρ hρ a c ha hu hc hne
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hρ0 : ρ ≠ 0 := by linarith
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0
  have hu' : ∀ z ∈ a.map conj, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    rw [Complex.norm_conj, hu w hw]
  set A : ℕ → ℂ := fun m => PowerSeries.coeff m (ser (a.map conj)) with hA
  obtain ⟨γ, hγ, hg⟩ := s_coef (a.map conj : List ℂ) ((Multiset.range (n + 1 + 1)).map c)
    (fun j => ∑ e ∈ Finset.range (j + 1), hs c (n + 1 + 1) e * A (j - e))
    (fun e => hne (by
      have := congrArg (Multiset.map conj) e
      rw [Multiset.map_map, Multiset.map_coe, List.map_map] at this
      exact this.symm.trans (by simp [Function.comp_def])))
    (by simp [ha])
    (fun z hz => by
      rcases Multiset.mem_add.1 hz with h | h
      · exact hu' z h
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
        exact hc i)
    (by
      have e1 : PowerSeries.mk (fun j => ∑ e ∈ Finset.range (j + 1), hs c (n + 1 + 1) e * A (j - e)) =
          PowerSeries.mk (hs c (n + 1 + 1)) * ser (a.map conj) := by
        ext m
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp only [PowerSeries.coeff_mk, hA]
      rw [e1, mul_right_comm, hs_ser, one_mul, Multiset.map_coe, Multiset.prod_coe, ser])
  obtain ⟨C, hC⟩ := exp_small (ρ ^ 2 + 2 * ρ ^ 2 * (6 * 2 ^ (n + 1 + 1)) / γ) (by positivity) (n + 1)
  refine ⟨C, (eventually_ge_atTop 1).mono fun j hj => ?_⟩
  obtain ⟨j', h1, h2, h3⟩ := hg j
  rw [Multiset.card_map, Multiset.card_range] at h2
  refine ⟨j', ⟨h1, by omega⟩, ∑ e ∈ Finset.range (j' + 1), Polynomial.monomial e ((ρ : ℂ) ^ e * (hs c (n + 1 + 1) e * A (j' - e) / (ρ : ℂ) ^ (j' - e))),
    fun s hs e => ?_, fun X hX => ?_⟩
  · rw [main_val hρ0 ha c hs]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff, hA]
    split_ifs <;> ring
  · have hε := (Real.exp_pos (-(C * j))).le
    have hp : 0 ≤ 2 * ρ ^ 2 * (6 * 2 ^ (n + 1 + 1)) / γ := by positivity
    have key := near (h := hs c (n + 1 + 1)) (A := A) (M := 2 ^ (n + 1 + 1)) (one_le_pow₀ one_le_two) hρ.le hγ hε (hs_bd hc _)
      (fun e => by simpa only [List.length_map, ha] using ser_bd _ hu' e) j' h3
      (le_trans (mul_le_mul_of_nonneg_left (by rw [pow_one]; linarith) hε) (hC j hj 1 (by omega)))
      (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (le_add_of_nonneg_left (by positivity)) _) hε) (hC j hj (j' + 1) (by omega)))
      (Y := X * (ρ : ℂ) ^ 2) (by
        rw [show X * (ρ : ℂ) ^ 2 - 1 = (X - ((ρ : ℂ) ^ 2)⁻¹) * (ρ : ℂ) ^ 2 by field_simp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right hX (by positivity))
    have hρp : 0 < ρ := by linarith
    refine le_of_mul_le_mul_right (key.trans_eq ?_) (pow_pos hρp j')
    rw [← abs_of_pos (pow_pos hρp j'), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 he))
    rw [Polynomial.eval_monomial, Nat.add_sub_cancel_left]
    push_cast
    field_simp
    ring

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity
