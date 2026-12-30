import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {a b x y : Qb p} {r s : ℝ} {f g : (Qb p)[X]}
theorem cl_p : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
theorem cl_ps (r : ℝ) : 0 < (p : ℝ) ^ r := Real.rpow_pos_of_pos (one_pos.trans cl_p) r
theorem cl_0 : ValuationAtLeast₂ a 0 ↔ ‖a‖ ≤ 1 := by simp [ValuationAtLeast₂]
theorem cl_e0 : HasValuationEq a 0 ↔ ‖a‖ = 1 := by simp [HasValuationEq]
theorem cl_z (r : ℝ) : ValuationAtLeast₂ (0 : Qb p) r := by simpa [ValuationAtLeast₂] using (cl_ps _).le
theorem cl_mono (h : ValuationAtLeast₂ a r) (l : s ≤ r) : ValuationAtLeast₂ a s := h.trans (Real.rpow_le_rpow_of_exponent_le cl_p.le (neg_le_neg l))
theorem cl_lt (h : ValuationAtLeast₂ a r) (k : HasValuationEq b s) (l : s < r) : ‖a‖ < ‖b‖ := h.trans_lt (k ▸ Real.rpow_lt_rpow_of_exponent_lt cl_p (neg_lt_neg l))
theorem norm_lt_one_of_valuation_ge_pos (h : ValuationAtLeast₂ a r) (l : 0 < r) : ‖a‖ < 1 := by simpa using cl_lt h (cl_e0.2 norm_one) l
theorem cl_le (h : ValuationAtLeast₂ a r) (k : HasValuationEq a s) : r ≤ s := not_lt.1 fun l => (cl_lt h k l).false
theorem cl_ne (k : HasValuationEq a s) : a ≠ 0 := norm_pos_iff.1 (k ▸ cl_ps _)
theorem cl_ex (h : a ≠ 0) : ∃ r, HasValuationEq a r := ⟨-Real.logb p ‖a‖, by rw [HasValuationEq, neg_neg, Real.rpow_logb (one_pos.trans cl_p) cl_p.ne' (norm_pos_iff.2 h)]⟩
theorem cl_mul (h : ValuationAtLeast₂ a r) (k : ValuationAtLeast₂ b s) : ValuationAtLeast₂ (a * b) (r + s) := by
  rw [ValuationAtLeast₂, norm_mul, neg_add, Real.rpow_add (one_pos.trans cl_p)]
  exact mul_le_mul h k (norm_nonneg _) (cl_ps _).le
theorem Ve_mul (h : HasValuationEq a r) (k : HasValuationEq b s) : HasValuationEq (a * b) (r + s) := by rw [HasValuationEq, norm_mul, neg_add, Real.rpow_add (one_pos.trans cl_p), h, k]
theorem cl_inv (h : HasValuationEq a r) : HasValuationEq a⁻¹ (-r) := by rw [HasValuationEq, norm_inv, h, Real.rpow_neg (Nat.cast_nonneg p) (-r)]
theorem cl_pow (h : ValuationAtLeast₂ a r) (n : ℕ) : ValuationAtLeast₂ (a ^ n) (n * r) := by
  induction n with
  | zero => simp [ValuationAtLeast₂]
  | succ n i => simpa [pow_succ, add_mul] using cl_mul i h
theorem cl_epow (h : HasValuationEq a r) (n : ℕ) : HasValuationEq (a ^ n) (n * r) := by
  induction n with
  | zero => simp [HasValuationEq]
  | succ n i => simpa [pow_succ, add_mul] using Ve_mul i h
theorem cl_neg (h : ValuationAtLeast₂ a r) : ValuationAtLeast₂ (-a) r := by rwa [ValuationAtLeast₂, norm_neg]
theorem cl_add (h : ValuationAtLeast₂ a r) (k : ValuationAtLeast₂ b r) : ValuationAtLeast₂ (a + b) r := (IsUltrametricDist.norm_add_le_max a b).trans (max_le h k)
theorem cl_sub (h : ValuationAtLeast₂ a r) (k : ValuationAtLeast₂ b r) : ValuationAtLeast₂ (a - b) r := sub_eq_add_neg a b ▸ cl_add h (cl_neg k)
theorem cl_sum {ι : Type} {t : Finset ι} {u : ι → Qb p} (h : ∀ i ∈ t, ValuationAtLeast₂ (u i) r) : ValuationAtLeast₂ (∑ i ∈ t, u i) r := Finset.sum_induction u (ValuationAtLeast₂ · r) (fun _ _ => cl_add) (cl_z r) h
theorem norm_eq_of_norm_sub_lt_norm₃ (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at this
theorem cl_near (k : HasValuationEq b s) (h : ValuationAtLeast₂ (a - b) r) (l : s < r) : HasValuationEq a s := (norm_eq_of_norm_sub_lt_norm₃ (cl_lt h k l)).trans k
theorem cl_root {n : ℕ} (n0 : n ≠ 0) (h : ValuationAtLeast₂ (a ^ n) (n * r)) : ValuationAtLeast₂ a r := by
  obtain rfl | o := eq_or_ne a 0
  · exact cl_z r
  obtain ⟨s, e⟩ := cl_ex o
  exact cl_mono e.le (le_of_mul_le_mul_left (cl_le h (cl_epow e n)) (by positivity))
theorem hasValuationEq_of_pow {n : ℕ} (n0 : n ≠ 0) (h : HasValuationEq (a ^ n) (n * r)) : HasValuationEq a r := by
  obtain ⟨s, e⟩ := cl_ex (a := a) fun z => cl_ne h (by rw [z, zero_pow n0])
  rwa [mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) ((cl_le h.le (cl_epow e n)).antisymm (cl_le (cl_epow e n).le h))]
theorem cl_nat (n : ℕ) : ValuationAtLeast₂ (n : Qb p) 0 := cl_0.2 (IsUltrametricDist.norm_natCast_le_one _ n)
theorem hasValuationEq_prime_one : HasValuationEq (p : Qb p) 1 := by
  rw [HasValuationEq, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, Real.rpow_neg_one]
theorem hasValuationEq_natCast_zero_of_not_dvd {n : ℕ} (h : ¬ p ∣ n) : HasValuationEq (n : Qb p) 0 := by
  rw [cl_e0, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact hp.out.coprime_iff_not_dvd.2 h
theorem hasValuationEq_zero_of_padicElementCondition (h : PadicElementCondition a) (o : a ≠ 0) : HasValuationEq a 0 := by
  obtain ⟨n, n0, e⟩ := h
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Nat.one_lt_pow n0 hp.out.one_lt)
  rw [hm, pow_succ, mul_eq_right₀ o] at e
  exact hasValuationEq_of_pow (n := 1 + m) (by omega) (by simp [e, HasValuationEq])
theorem cl_te' (h : PadicElementCondition a) : ValuationAtLeast₂ a 0 := (eq_or_ne a 0).elim (fun e => e ▸ cl_z 0) fun o => (hasValuationEq_zero_of_padicElementCondition h o).le
theorem Vg_add_pow_pow_sub (h : ValuationAtLeast₂ x s) (k : ValuationAtLeast₂ y s) (e : ℕ) : ValuationAtLeast₂ ((x + y) ^ p ^ e - x ^ p ^ e - y ^ p ^ e) (1 + p ^ e * s) := by
  rw [add_pow_prime_pow_eq' hp.out, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
  refine cl_mul hasValuationEq_prime_one.le (cl_sum fun i m => ?_)
  convert cl_mul (cl_mul (cl_pow h i) (cl_pow k (p ^ e - i))) (cl_nat _) using 1
  rw [Nat.cast_sub (Finset.mem_Ioo.1 m).2.le]; push_cast; ring
theorem cl_ev (h : ∀ i, ValuationAtLeast₂ (f.coeff i) s) (k : ValuationAtLeast₂ x 0) : ValuationAtLeast₂ (f.eval x) s := by
  rw [eval_eq_sum_range]
  exact cl_sum fun i _ => by simpa using cl_mul (h i) (cl_pow k i)
theorem cl_lip (h : ∀ i, ValuationAtLeast₂ (f.coeff i) s) (k : ValuationAtLeast₂ x 0) (l : ValuationAtLeast₂ y 0) (o : ValuationAtLeast₂ (x - y) r) : ValuationAtLeast₂ (f.eval x - f.eval y) (s + r) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine cl_sum fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  simpa using cl_mul (h i) (cl_mul (cl_sum (r := 0) fun j _ => by simpa using cl_mul (cl_pow k j) (cl_pow l (i - 1 - j))) o)
theorem cl_cm (h : ∀ i, ValuationAtLeast₂ (f.coeff i) s) (k : ∀ i, ValuationAtLeast₂ (g.coeff i) r) (i : ℕ) : ValuationAtLeast₂ ((f * g).coeff i) (s + r) := coeff_mul f g i ▸ cl_sum fun _ _ => cl_mul (h _) (k _)
theorem cl_cC (h : ValuationAtLeast₂ a r) (i : ℕ) : ValuationAtLeast₂ ((C a).coeff i) r := by
  rw [coeff_C]; split_ifs; exacts [h, cl_z r]
theorem valuation_ge_coeff_X_zero (i : ℕ) : ValuationAtLeast₂ ((X : (Qb p)[X]).coeff i) 0 := by
  rw [coeff_X]; split_ifs <;> simp [cl_0]
theorem valuation_ge_coeff_comp (h : ∀ i, ValuationAtLeast₂ (f.coeff i) s) (k : ∀ i, ValuationAtLeast₂ (g.coeff i) 0) (i : ℕ) : ValuationAtLeast₂ ((f.comp g).coeff i) s := by
  have : ∀ n i, ValuationAtLeast₂ ((g ^ n).coeff i) 0 := fun n => by
    induction n with
    | zero => exact cl_cC (a := 1) (by simp [cl_0])
    | succ n e => simpa [pow_succ] using cl_cm e k
  rw [comp_eq_sum_left, sum_def, finsetSum_coeff]
  exact cl_sum fun n _ => by simpa using cl_mul (h n) (this n i)
theorem valuation_ge_coeff_derivative (h : ∀ i, ValuationAtLeast₂ (f.coeff i) s) (i : ℕ) : ValuationAtLeast₂ ((derivative f).coeff i) s := by
  simpa [coeff_derivative] using cl_mul (h (i + 1)) (cl_nat (i + 1))
theorem hasValuationEq_eval_zero_of_coeff_zero (h : ∀ i, ValuationAtLeast₂ (f.coeff i) 0) (k : ValuationAtLeast₂ x r) (l : 0 < r) (u : HasValuationEq (f.coeff 0) 0) : HasValuationEq (f.eval x) 0 :=
  cl_near u (by simpa [coeff_zero_eq_eval_zero] using cl_lip h (cl_mono k l.le) (cl_z 0) (y := 0) (by simpa using k)) l
theorem cl_as (h : ValuationAtLeast₂ a (p * s)) (l : s ≤ 0) (e : y ^ p - y = a) : ValuationAtLeast₂ y s := by
  by_contra n
  obtain ⟨r, o⟩ := cl_ex (a := y) fun z => n (z ▸ cl_z s)
  have i : r < s := not_le.1 fun i => n (cl_mono o.le i)
  have := cl_le h (cl_near (cl_epow o p) (by simpa [← e] using cl_neg o.le) (by nlinarith [cl_p (p := p)]))
  nlinarith [cl_p (p := p)]
variable {K : IntermediateField ℚ_[p] (Qb p)} (σ : Qb p ≃ₐ[K] Qb p)
theorem cl_iso (z : Qb p) : ‖σ z‖ = ‖z‖ := (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) z).symm
theorem valuation_ge_map_automorphism (h : ValuationAtLeast₂ a r) : ValuationAtLeast₂ (σ a) r := (cl_iso σ a).trans_le h
theorem cl_K (h : a ∈ K) : σ a = a := σ.commutes ⟨a, h⟩
theorem cl_fix (t : ∀ a, PadicElementCondition a → a ∈ K) (h : ‖x ^ p - x‖ < 1) : ‖σ x - x‖ < 1 := by
  have m : (X ^ p - X : (Qb p)[X]).Monic := monic_X_pow p |>.sub_of_left (by simpa using hp.out.one_lt)
  obtain ⟨z, o, l⟩ : ∃ z ∈ (X ^ p - X : (Qb p)[X]).roots, ‖x - z‖ < 1 := by
    by_contra! n
    have := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic m x
    simp only [eval_sub, eval_pow, eval_X] at this
    refine h.not_ge (this ▸ Multiset.prod_induction (1 ≤ ‖·‖) _ (fun a b c d => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le c d) norm_one.ge ?_)
    simpa only [Multiset.forall_mem_map_iff] using n
  have := IsUltrametricDist.norm_add_le_max (σ (x - z)) (-(x - z))
  rw [cl_iso, norm_neg, max_self, map_sub, cl_K σ (t z ⟨1, one_ne_zero, by simpa [sub_eq_zero] using isRoot_of_mem_roots o⟩)] at this
  exact lt_of_le_of_lt (by rwa [neg_sub, sub_add_sub_cancel] at this) l
variable (F : IntermediateField K (Qb p)) (e : ℕ)
def clP (x : Qb p) (r : ℝ) : Prop := ∃ y ∈ F, ValuationAtLeast₂ (x - y ^ p ^ e) r
variable {F e} {δ : ℝ}
theorem nearPower_of_valuation_ge_sub (h : clP F e x r) (k : ValuationAtLeast₂ (y - x) r) : clP F e y r := let ⟨z, m, l⟩ := h; ⟨z, m, by simpa using cl_add k l⟩
theorem nearPower_pow_prime_pow (h : x ∈ F) {n : ℕ} (l : e ≤ n) (r : ℝ) : clP F e (x ^ p ^ n) r := ⟨x ^ p ^ (n - e), pow_mem h _, by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel l, sub_self]; exact cl_z r⟩
theorem cl_Pt (t : ∀ a, PadicElementCondition a → a ∈ K) (h : PadicElementCondition x) (r : ℝ) : clP F e x r := by
  obtain ⟨n, n0, o⟩ := id h
  have : ∀ i, x ^ p ^ (n * i) = x := fun i => by
    induction i with
    | zero => simp
    | succ i k => rw [mul_add_one, pow_add, pow_mul, k, o]
  exact this e ▸ nearPower_pow_prime_pow (F.algebraMap_mem ⟨x, t x h⟩) (Nat.le_mul_of_pos_left e n0.bot_lt) r
theorem nearPower_mul (d : 0 ≤ δ) (u : ValuationAtLeast₂ x r) (v : ValuationAtLeast₂ y s) (h : clP F e x (r + δ)) (k : clP F e y (s + δ)) : clP F e (x * y) (r + s + δ) := by
  obtain ⟨a, m, h⟩ := h
  obtain ⟨b, n, k⟩ := k
  refine ⟨a * b, mul_mem m n, ?_⟩
  convert cl_add (add_assoc r s δ ▸ cl_mul u k) (add_right_comm r δ s ▸ cl_mul h (cl_sub v (cl_mono k (by linarith)))) using 1
  ring
theorem cl_Pi (d : 0 < δ) (u : HasValuationEq x r) (h : clP F e x (r + δ)) : clP F e x⁻¹ (-r + δ) := by
  obtain ⟨a, m, h⟩ := h
  have v := cl_near u (neg_sub x _ ▸ cl_neg h) (by linarith)
  refine ⟨a⁻¹, inv_mem m, ?_⟩
  convert cl_mul (cl_mul (cl_neg h) (cl_inv u).le) (cl_inv v).le using 1
  · have := cl_ne u
    have := cl_ne v
    rw [inv_pow]; field
  · ring
theorem nearPower_neg (o : p ≠ 2) (h : clP F e x r) : clP F e (-x) r :=
  let ⟨z, m, l⟩ := h; ⟨-z, neg_mem m, by rw [(hp.out.odd_of_ne_two o).pow.neg_pow, neg_sub_neg, ← neg_sub]; exact cl_neg l⟩
variable (F e) in
def clO (o : p ≠ 2) (d : 0 < δ) (l : δ ≤ 1) : Subring (Qb p) where
  carrier := {x | ValuationAtLeast₂ x 0 ∧ clP F e x δ}
  mul_mem' := fun ⟨a, b⟩ ⟨c, k⟩ => ⟨by simpa using cl_mul a c, by simpa using nearPower_mul d.le a c (by simpa) (by simpa)⟩
  one_mem' := ⟨by simp [cl_0], by simpa using nearPower_pow_prime_pow (one_mem F) le_rfl δ⟩
  zero_mem' := ⟨cl_z 0, by simpa [hp.out.ne_zero] using nearPower_pow_prime_pow (zero_mem F) le_rfl δ⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨cl_neg a, nearPower_neg o b⟩
  add_mem' := fun ⟨a, y, m, b⟩ ⟨c, z, n, k⟩ => ⟨cl_add a c, y + z, add_mem m n, by
    convert cl_sub (cl_add b k) (cl_mono (Vg_add_pow_pow_sub (x := y) (y := z) (s := 0) (cl_root (NeZero.ne (p ^ e)) (by simpa using cl_sub a (cl_mono b d.le)))
      (cl_root (NeZero.ne (p ^ e)) (by simpa using cl_sub c (cl_mono k d.le))) e) (by simpa)) using 1
    ring⟩
variable {o : p ≠ 2} {d : 0 < δ} {l : δ ≤ 1}
theorem eval_mem_subsemiring_of_coeff_mem {S : Type} [SetLike S (Qb p)] [SubsemiringClass S (Qb p)] {O : S} (h : ∀ i, f.coeff i ∈ O) (k : x ∈ O) : f.eval x ∈ O := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h i) (pow_mem k i)
theorem inv_mem_nearPowerRing_of_hasValuationEq_zero (h : x ∈ clO F e o d l) (u : HasValuationEq x 0) : x⁻¹ ∈ clO F e o d l := ⟨cl_mono (cl_inv u).le (by simp), by simpa using cl_Pi d u (by simpa using h.2)⟩
theorem mem_nearPowerRing_of_eval_mem (h : ∀ i, f.coeff i ∈ clO F e o d l) (u : HasValuationEq (f.coeff 1) 0) (k : ValuationAtLeast₂ x r) (r0 : 0 < r) (m : f.eval x ∈ clO F e o d l) : x ∈ clO F e o d l := by
  have x0 := cl_mono k r0.le
  have A : ∀ n : ℕ, ∃ y ∈ clO F e o d l, ValuationAtLeast₂ (x - y) (r + n * r) := fun n => by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simpa⟩
    | succ n i =>
      obtain ⟨y, a, b⟩ := i
      refine ⟨y + (f.coeff 1)⁻¹ * (f.eval x - f.eval y), add_mem a (mul_mem (inv_mem_nearPowerRing_of_hasValuationEq_zero (h 1) u) (sub_mem m (eval_mem_subsemiring_of_coeff_mem h a))), ?_⟩
      have y1 : ValuationAtLeast₂ y r := by simpa using cl_sub k (cl_mono b (le_add_of_nonneg_right (by positivity)))
      have c : ∀ i, ValuationAtLeast₂ (f.divX.coeff i) 0 := fun i => coeff_divX (p := f) ▸ (h _).1
      have q : ∀ z, f.eval z = z * f.divX.eval z + f.coeff 0 := fun z => by simpa only [eval_add, eval_mul, eval_X, eval_C] using (congrArg (eval z) (X_mul_divX_add f)).symm
      have s1 := cl_mul k (cl_lip c x0 a.1 b)
      have s2 := cl_mul (cl_lip c a.1 (cl_z 0) (r := r) (by simpa)) b
      rw [← coeff_zero_eq_eval_zero, coeff_divX] at s2
      simp only [zero_add] at s1 s2
      convert cl_mul (cl_neg (cl_inv u).le) (cl_add s1 s2) using 1
      · have := cl_ne u
        rw [q x, q y]; field
      · push_cast; ring
  obtain ⟨n, b⟩ := exists_nat_ge (δ / r)
  obtain ⟨y, a, c⟩ := A n
  exact ⟨x0, nearPower_of_valuation_ge_sub a.2 (cl_mono c (by linarith [(div_le_iff₀ r0).1 b]))⟩
end ProPGrothendieck.CurveTowers.R
