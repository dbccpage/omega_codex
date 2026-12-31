import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.RestrictedSeries
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L Filter Topology
variable {p : ℕ} [Fact p.Prime] {α ι : Type} {r : ℝ} {a b c : ℂ_[p]}

theorem norm_add_le_of_le₉ (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
theorem norm_sub_le_of_le₅ (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by rw [sub_eq_add_neg]; exact norm_add_le_of_le₉ h (by rwa [norm_neg])
theorem norm_le_of_norm_sub_le (h : ‖a‖ ≤ r) (k : ‖a - b‖ ≤ r) : ‖b‖ ≤ r := by simpa only [sub_sub_cancel] using norm_sub_le_of_le₅ h k
theorem norm_sub_le_trans₂ (h : ‖a - b‖ ≤ r) (k : ‖b - c‖ ≤ r) : ‖a - c‖ ≤ r := by simpa only [sub_add_sub_cancel] using norm_add_le_of_le₉ h k
theorem norm_sub_le_symm (h : ‖a - b‖ ≤ r) : ‖b - a‖ ≤ r := by rwa [norm_sub_rev]
theorem nmul (h : ‖a‖ ≤ r) (k : ‖b‖ ≤ 1) : ‖a * b‖ ≤ r := (norm_mul_le_of_le h k).trans_eq (mul_one _)
theorem npow (h : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
theorem norm_sum_le_of_forall_le₇ {t : Finset α} {f : α → ℂ_[p]} (h0 : 0 ≤ r) (h : ∀ i ∈ t, ‖f i‖ ≤ r) : ‖∑ i ∈ t, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h
theorem norm_prime_pow_padicComplex₂ (k : ℕ) : ‖(p : ℂ_[p]) ^ k‖ = (p : ℝ)⁻¹ ^ k := by rw [norm_pow, WeightCharacter.norm_p]
theorem prime_pow_ne_zero₅ (k : ℕ) : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ WeightCharacter.p_ne

variable (p)
theorem inv_prime_pow_pos₂ (k : ℕ) : 0 < (p : ℝ)⁻¹ ^ k := norm_prime_pow_padicComplex₂ (p := p) k ▸ norm_pos_iff.2 (prime_pow_ne_zero₅ k)
theorem inv_prime_pow_anti {k l : ℕ} (h : k ≤ l) : (p : ℝ)⁻¹ ^ l ≤ (p : ℝ)⁻¹ ^ k := pow_le_pow_of_le_one (by positivity) (Nat.cast_inv_le_one _) h
theorem inv_prime_pow_le_one₂ (k : ℕ) : (p : ℝ)⁻¹ ^ k ≤ 1 := inv_prime_pow_anti p k.zero_le
theorem inv_prime_pow_succ_lt_one (k : ℕ) : (p : ℝ)⁻¹ ^ (k + 1) < 1 :=
  pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)) k.succ_ne_zero
theorem tendsto_inv_prime_pow_zero : Tendsto (fun k : ℕ => (p : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by simpa only [zero_add, pow_one] using inv_prime_pow_succ_lt_one p 0)
theorem norm_prime_pow_le_one (k : ℕ) : ‖(p : ℂ_[p]) ^ k‖ ≤ 1 := (norm_prime_pow_padicComplex₂ k).trans_le (inv_prime_pow_le_one₂ p k)
variable {p}

open MvPolynomial in
theorem mv_le [Finite ι] {Q : MvPolynomial ι ℂ_[p]} (h : ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ r) (m) : ‖Q.coeff m‖ ≤ r := by
  have key (n) (Q : MvPolynomial (Fin n) ℂ_[p]) (h : ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ r) (m) : ‖Q.coeff m‖ ≤ r := by
    induction n with
    | zero =>
      have := h 0 (·.elim0)
      rwa [eval_zero, CompatibilityTheory.MvPolynomial.constantCoeff_eq, Subsingleton.elim 0 m] at this
    | succ n ih =>
      rw [← m.cons_tail, ← CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff]
      refine ih _ (fun x hx => ?_) _
      rw [← Polynomial.coeff_map]
      refine WeightCharacter.coeff_le (fun w hw => ?_) _
      rw [← eval_eq_eval_mv_eval']
      exact h _ (Fin.cases hw.le hx)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rw [← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain e e.injective]
  exact key n _ (fun x hx => by rw [eval_rename]; exact h _ fun _ => hx _) _

theorem fiber_le {t : Finset α} (d : α → ℕ) {c : α → ℂ_[p]} (h : ∀ x : ℂ_[p], ‖x‖ = 1 → ‖∑ m ∈ t, x ^ d m * c m‖ ≤ r) (n) :
    ‖∑ m ∈ t with d m = n, c m‖ ≤ r := by
  have := WeightCharacter.coeff_le (F := ∑ m ∈ t, .monomial (d m) (c m)) (fun x hx => by simpa [Polynomial.eval_finset_sum, mul_comm] using h x hx) n
  simpa [Polynomial.coeff_monomial, Finset.sum_filter] using this

theorem tail_le {t : Finset α} (d : α → ℕ) {c : α → ℂ_[p]} (h : ∀ x : ℂ_[p], ‖x‖ = 1 → ‖∑ m ∈ t, x ^ d m * c m‖ ≤ 1) (e : ℕ) :
    ‖∑ m ∈ t with ¬ d m ≤ e, (p : ℂ_[p]) ^ d m * c m‖ ≤ (p : ℝ)⁻¹ ^ e := by
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to fun _ => Finset.mem_image_of_mem d]
  refine norm_sum_le_of_forall_le₇ (by positivity) fun n _ => ?_
  rw [Finset.sum_congr rfl (g := fun m => (if ¬ n ≤ e then (p : ℂ_[p]) ^ n else 0) * c m) fun m hm => by rw [(Finset.mem_filter.1 hm).2, ite_zero_mul],
    ← Finset.mul_sum]
  refine nmul ?_ (fiber_le d h n)
  split_ifs
  · simp
  · exact (norm_prime_pow_padicComplex₂ n).trans_le (inv_prime_pow_anti p (by omega))

theorem eval_le {F : ℂ_[p][X]} (h : ∀ i, ‖F.coeff i‖ ≤ r) (k : ‖a‖ ≤ 1) : ‖F.eval a‖ ≤ r := by
  rw [F.eval_eq_sum_range]
  exact norm_sum_le_of_forall_le₇ ((norm_nonneg _).trans (h 0)) fun i _ => nmul (h i) (npow k i)

theorem tendsto_coeff (k : ℕ) {F : ℕ → ℂ_[p][X]} (b : ∀ n i, ‖(F n).coeff i‖ ≤ 1)
    (z : ∀ᶠ m : ℕ in atTop, Tendsto (fun n => (F n).eval ((p : ℂ_[p]) ^ m)) atTop (𝓝 0)) : Tendsto (fun n => (F n).coeff k) atTop (𝓝 0) := by
  have e (G : ℂ_[p][X]) (t) : G.eval t - G.coeff 0 = t * G.divX.eval t := by
    rw [sub_eq_iff_eq_add]; simpa [-Polynomial.X_mul_divX_add] using congrArg (Polynomial.eval t) G.X_mul_divX_add.symm
  induction k using Nat.strong_induction_on generalizing F with | _ k ih =>
  have b' (n i) : ‖(F n).divX.coeff i‖ ≤ 1 := by rw [Polynomial.coeff_divX]; exact b _ _
  have h0 : Tendsto (fun n => (F n).coeff 0) atTop (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => by
    obtain ⟨m, t, l⟩ := (z.and ((tendsto_inv_prime_pow_zero p).eventually_le_const pos)).exists
    filter_upwards [t.eventually_mem (Metric.closedBall_mem_nhds _ pos)] with n hn
    rw [mem_closedBall_zero_iff] at hn ⊢
    exact norm_le_of_norm_sub_le hn (by rw [e]; exact nmul ((norm_prime_pow_padicComplex₂ m).trans_le l) (eval_le (b' n) (norm_prime_pow_le_one p m)))
  cases k with
  | zero => exact h0
  | succ k =>
    simp only [← Polynomial.coeff_divX]
    refine ih k k.lt_succ_self b' (z.mono fun m t => ?_)
    simpa only [e, sub_zero, zero_div, mul_div_cancel_left₀ _ (prime_pow_ne_zero₅ m)] using (t.sub h0).div_const ((p : ℂ_[p]) ^ m)

theorem tate_zero (φ : ∀ t : ℂ_[p], ‖t‖ ≤ 1 → ℂ_[p]) (b : ∀ t h, ‖φ t h‖ ≤ 1) (a : ∀ ε > (0 : ℝ), ∃ F : ℂ_[p][X], ∀ t h, ‖φ t h - F.eval t‖ ≤ ε)
    (z : ∀ᶠ m in atTop, φ _ (norm_prime_pow_le_one p m) = 0) (t h) : φ t h = 0 := by
  choose F hF using fun n => a _ (inv_prime_pow_pos₂ p n)
  have T (k) := tendsto_coeff k (F := F) (fun n => WeightCharacter.coeff_le fun w hw => norm_le_of_norm_sub_le (b w hw.le) ((hF n _ _).trans (inv_prime_pow_le_one₂ p n)))
    (z.mono fun m e => squeeze_zero_norm (fun n => by simpa only [e, zero_sub, norm_neg] using hF n _ (norm_prime_pow_le_one p m)) (tendsto_inv_prime_pow_zero p))
  refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_inv_prime_pow_zero p) fun n => norm_le_of_norm_sub_le (eval_le (fun k => ?_) h) (norm_sub_le_symm (hF n t h)))
  rw [← sub_zero ((F n).coeff k)]
  refine le_of_tendsto ((T k).const_sub _).norm (eventually_atTop.2 ⟨n, fun m le => ?_⟩)
  rw [← Polynomial.coeff_sub]
  refine WeightCharacter.coeff_le (fun w hw => ?_) _
  rw [Polynomial.eval_sub]
  exact norm_sub_le_trans₂ (norm_sub_le_symm (hF n w hw.le)) ((hF m _ _).trans (inv_prime_pow_anti p le))
end ArtinAllFields.EF.An.RatioSeries
