import Gln.ForMathlib.Complements

open NumberField Finset

namespace Science.SixExponentials

universe u v

variable {K : Type*} [Field K] [NumberField K]

private lemma house_pow_le_pow (α : K) (i : ℕ) : house (α ^ i) ≤ house α ^ i := by
  simpa only [house, map_pow] using norm_pow_le (canonicalEmbedding K α) i

lemma exists_siegel_const (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] (a : α → β → K) (A : ℝ),
      1 ≤ A → 0 < Fintype.card α → 2 * Fintype.card α ≤ Fintype.card β →
      (∀ k l, IsIntegral ℤ (a k l)) → (∀ k l, house (a k l) ≤ A) →
      ∃ ξ : β → K, ξ ≠ 0 ∧ (∀ l, IsIntegral ℤ (ξ l)) ∧ (∀ k, ∑ l, ξ l * a k l = 0) ∧
        ∀ l, house (ξ l) ≤ c * Fintype.card β * A := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β]
      (a : Matrix α β (𝓞 K)) (A : ℝ), a ≠ 0 → 0 < Fintype.card α →
      Fintype.card α < Fintype.card β → (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l).1 ≤
        c * (c * (Fintype.card β : ℝ) * A) ^
          ((Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))) :=
    ⟨_, fun a _ ha h0 h1 hA => house.exists_ne_zero_int_vec_house_le K a ha h0 h1 rfl hA rfl⟩
  have hc1 : 1 ≤ |c| + 1 := by linarith [abs_nonneg c]
  refine ⟨(|c| + 1) ^ 2, one_le_pow₀ hc1, fun {α β} _ _ a A hA h0 h2 hint hh => ?_⟩
  have hq : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast (by omega : 1 ≤ Fintype.card β)
  have : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  by_cases ha : a = 0
  · refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary β)),
      fun _ => isIntegral_one, fun k => by simp [ha], fun l => ?_⟩
    have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    rw [h1]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hq) hA
  obtain ⟨ξ, hξ, hmul, hb⟩ := hc (Matrix.of fun k l => (⟨a k l, hint k l⟩ : 𝓞 K)) A
    (fun h => ha (by
      funext k l
      exact congrArg Subtype.val (congrFun (congrFun h k) l))) h0 (by omega) hh
  refine ⟨fun l => (ξ l).1, fun h => hξ (funext fun l => Subtype.ext (congrFun h l)),
    fun l => (ξ l).2, fun k => ?_, fun l => (hb l).trans ?_⟩
  · have := congrArg (algebraMap (𝓞 K) K) (congrFun hmul k)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · have hp : (0 : ℝ) < Fintype.card α := by exact_mod_cast h0
    have hpq : 2 * (Fintype.card α : ℝ) ≤ Fintype.card β := by exact_mod_cast h2
    set e : ℝ := (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - (Fintype.card α : ℝ))
    have he0 : 0 ≤ e := div_nonneg hp.le (by linarith)
    have he1 : e ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have norms_le_uniformBound : 1 ≤ (|c| + 1) * Fintype.card β * A :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hq) hA
    calc c * (c * (Fintype.card β : ℝ) * A) ^ e
        ≤ |c| * |c * (Fintype.card β : ℝ) * A| ^ e := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          gcongr
          exact Real.abs_rpow_le_abs_rpow _ _
      _ ≤ (|c| + 1) * ((|c| + 1) * Fintype.card β * A) ^ e := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card β),
            abs_of_nonneg (by linarith : (0 : ℝ) ≤ A)]
          gcongr <;> linarith
      _ ≤ (|c| + 1) * ((|c| + 1) * Fintype.card β * A) ^ (1 : ℝ) := by
          gcongr
      _ = _ := by rw [Real.rpow_one]; ring

lemma one_le_norm_mul_pow {γ : K} (hγ : IsIntegral ℤ γ) (h0 : γ ≠ 0) (σ : K →+* ℂ) {B : ℝ}
    (hB : house γ ≤ B) : 1 ≤ ‖σ γ‖ * B ^ (Module.finrank ℚ K - 1) := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hγ)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact h0 (by simpa using hm.symm)
  have h1 : (1 : ℝ) ≤ ‖Algebra.norm ℚ γ‖ := by
    rw [← hm, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs hm0
  refine h1.trans ((norm_norm_le_norm_mul_house_pow γ σ).trans ?_)
  gcongr
  exact house_nonneg _

lemma exists_monomial_bound {τ : Type*} [Fintype τ] (α : τ → K) :
    ∃ (E : ℤ) (H : ℝ), E ≠ 0 ∧ 1 ≤ H ∧ |(E : ℝ)| ≤ H ∧ ∀ (T : ℕ) (e : τ → ℕ), (∀ s, e s ≤ T) →
      IsIntegral ℤ ((E : K) ^ T * ∏ s, α s ^ e s) ∧ house ((E : K) ^ T * ∏ s, α s ^ e s) ≤ H ^ T := by
  classical
  obtain ⟨δ, hδ, hint⟩ := exists_integral_multiples ℤ ℚ (univ.image α)
  set h : ℝ := 1 + ∑ s, house (α s)
  have h1 : 1 ≤ h := le_add_of_nonneg_right (sum_nonneg fun s _ => house_nonneg _)
  have hs : ∀ s, house (α s) ≤ h := fun s =>
    (single_le_sum (fun s _ => house_nonneg (α s)) (mem_univ s)).trans (le_add_of_nonneg_left one_pos.le)
  have hE : δ ^ Fintype.card τ ≠ 0 := pow_ne_zero _ hδ
  have hE1 : (1 : ℝ) ≤ |((δ ^ Fintype.card τ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hE
  have hp : 1 ≤ h ^ Fintype.card τ := one_le_pow₀ h1
  refine ⟨δ ^ Fintype.card τ, |((δ ^ Fintype.card τ : ℤ) : ℝ)| * h ^ Fintype.card τ, hE,
    one_le_mul_of_one_le_of_one_le hE1 hp, le_mul_of_one_le_right (abs_nonneg _) hp,
    fun T e he => ⟨?_, ?_⟩⟩
  · have : ((δ ^ Fintype.card τ : ℤ) : K) ^ T * ∏ s, α s ^ e s =
        ∏ s, ((δ : K) ^ (T - e s) * (δ • α s) ^ e s) := by
      have h2 : ∀ s, (δ : K) ^ (T - e s) * (δ • α s) ^ e s = (δ : K) ^ T * α s ^ e s := fun s => by
        rw [zsmul_eq_mul, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (he s)]
      simp only [h2, prod_mul_distrib, prod_const, card_univ, Int.cast_pow]
      ring
    rw [this]
    refine IsIntegral.prod _ fun s _ => IsIntegral.mul (IsIntegral.pow ?_ _)
      ((hint _ (mem_image_of_mem _ (mem_univ s))).pow _)
    exact isIntegral_algebraMap (x := δ)
  · refine (house_mul_le _ _).trans ?_
    rw [mul_pow]
    refine mul_le_mul ((house_pow_le_pow _ _).trans (by rw [house_intCast, Int.cast_abs])) ?_
      (house_nonneg _) (by positivity)
    calc house (∏ s, α s ^ e s) ≤ ∏ s, house (α s ^ e s) := by
          simpa [house, map_prod] using Finset.norm_prod_le univ
            fun s => canonicalEmbedding K (α s) ^ e s
      _ ≤ ∏ _s : τ, h ^ T := by
          refine prod_le_prod₀ (fun s _ => house_nonneg _) fun s _ => (house_pow_le_pow _ _).trans ?_
          exact (pow_le_pow_left₀ (house_nonneg _) (hs s) _).trans (pow_le_pow_right₀ h1 (he s))
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, ← pow_mul, mul_comm]

private lemma eq_zero_of_exp_mul_eq_one {κ : Type*} [Nontrivial κ] {y : κ → ℂ}
    (hy : LinearIndependent ℚ y) {w : ℂ} (h : ∀ j, Complex.exp (w * y j) = 1) : w = 0 := by
  by_contra hw
  choose k hk using fun j => Complex.exp_eq_one_iff.1 (h j)
  obtain ⟨i, j, hij⟩ := exists_pair_ne κ
  have hki : k i ≠ 0 := fun h0 => by
    have := hk i
    rw [h0] at this
    exact mul_ne_zero hw (hy.ne_zero i) (by simpa using this)
  have h2 : LinearIndependent ℚ ![y i, y j] := by
    have := hy.comp ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm])
    convert this using 1
    funext a
    fin_cases a <;> rfl
  have := (LinearIndependent.pair_iff.1 h2 (k j) (-k i) (by
    apply mul_left_cancel₀ hw
    simp only [Rat.smul_def, Rat.cast_neg, Rat.cast_intCast]
    linear_combination (k j : ℂ) * hk i - (k i : ℂ) * hk j)).2
  exact hki (by simpa using this)

lemma eq_zero_of_sum_exp_eq_zero {κ β : Type*} [Fintype κ] [Nontrivial κ] [Fintype β] {y : κ → ℂ}
    (hy : LinearIndependent ℚ y) {w : β → ℂ} (hw : Function.Injective w) {c : β → ℂ}
    (h : ∀ n : κ → ℕ, ∑ b, c b * Complex.exp (w b * ∑ j, (n j : ℂ) * y j) = 0) : c = 0 := by
  classical
  let χ : β → Multiplicative (κ → ℕ) →* ℂ := fun b =>
    { toFun := fun n => Complex.exp (w b * ∑ j, (n.toAdd j : ℂ) * y j)
      map_one' := by simp
      map_mul' := fun m n => by
        simp [add_mul, sum_add_distrib, mul_add, Complex.exp_add] }
  have hχ : Function.Injective χ := fun a b hab => by
    apply hw
    rw [← sub_eq_zero]
    refine eq_zero_of_exp_mul_eq_one hy fun j => ?_
    have := DFunLike.congr_fun hab (Multiplicative.ofAdd (Pi.single j 1))
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.single_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true] at this
    rw [sub_mul, Complex.exp_sub, this, div_self (Complex.exp_ne_zero _)]
  have hli := (linearIndependent_monoidHom (Multiplicative (κ → ℕ)) ℂ).comp χ hχ
  funext b
  refine Fintype.linearIndependent_iff.1 hli c ?_ b
  funext n
  simpa [χ] using h n.toAdd

end Science.SixExponentials
