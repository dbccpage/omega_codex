import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.IntegersOfSmallNorm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
section
variable {R : Type} [CommRing R]

private theorem exists_one_add_pow_eq_quadratic_remainder (t : R) (n : ℕ) : ∃ r, (1 + t) ^ n = 1 + n * t + t ^ 2 * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨n + r + t * r, by rw [pow_succ, hr]; push_cast; ring⟩

private theorem exists_one_add_sq_mul_pow_prime_pow_eq (p : ℕ) (y : R) (j : ℕ) : ∃ z, (1 + (p : R) ^ 2 * y) ^ (p ^ j) = 1 + (p : R) ^ (j + 2) * (y + p * z) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨r, hr⟩ := exists_one_add_pow_eq_quadratic_remainder ((p : R) ^ (j + 2) * (y + p * z)) p
    exact ⟨z + (p : R) ^ j * (y + p * z) ^ 2 * r, by rw [pow_succ p j, pow_mul, hz, hr]; ring⟩

private theorem isCoprime_one_add_pow_succ_mul (p : ℕ) (j : ℕ) (y : R) : IsCoprime (1 + (p : R) ^ (j + 1) * y) p :=
  ⟨1, -((p : R) ^ j * y), by ring⟩

variable {L : Type} [NormedField L] {p : ℕ} {A : R → L}

private theorem additive_on_coprime_apply_one (hA : ∀ x y, IsCoprime x (p : R) → IsCoprime y (p : R) → A (x * y) = A x + A y) : A 1 = 0 := by
  have := hA 1 1 isCoprime_one_left isCoprime_one_left
  simpa using this

private theorem additive_on_coprime_apply_pow (hA : ∀ x y, IsCoprime x (p : R) → IsCoprime y (p : R) → A (x * y) = A x + A y) {x : R} (hx : IsCoprime x (p : R)) (n : ℕ) :
    A (x ^ n) = n * A x := by
  induction n with
  | zero => simpa using additive_on_coprime_apply_one hA
  | succ n ih => rw [pow_succ, hA _ _ hx.pow_left hx, ih]; push_cast; ring

private theorem exists_additive_one_add_pow_mul_eq_zero (hp : p ≠ 0) (hA : ∀ x y, IsCoprime x (p : R) → IsCoprime y (p : R) → A (x * y) = A x + A y) {s : Set R}
    (hs : Submodule.span ℤ s = ⊤) (h0 : ∀ b ∈ s, A (1 + (p : R) ^ 2 * b) = 0) (j : ℕ) (y : R) :
    ∃ z, A (1 + (p : R) ^ (j + 2) * (y + p * z)) = 0 := by
  let S : AddSubmonoid R :=
    { carrier := {y | ∃ z, A (1 + (p : R) ^ (j + 2) * (y + p * z)) = 0}
      zero_mem' := ⟨0, by simpa using additive_on_coprime_apply_one hA⟩
      add_mem' := by
        rintro a b ⟨z, hz⟩ ⟨w, hw⟩
        refine ⟨z + w + (p : R) ^ (j + 1) * (a + p * z) * (b + p * w), ?_⟩
        have := hA _ _ (isCoprime_one_add_pow_succ_mul p (j + 1) (a + p * z)) (isCoprime_one_add_pow_succ_mul p (j + 1) (b + p * w))
        rw [hz, hw, add_zero] at this
        rw [← this]; congr 1; ring }
  let T : AddSubgroup R :=
    { S with
      neg_mem' := by
        intro a ha
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
        obtain ⟨z, hz⟩ := S.nsmul_mem ha q
        refine ⟨z + a, ?_⟩
        rw [← hz]; congr 1; simp only [nsmul_eq_mul, Nat.succ_eq_add_one]; push_cast; ring }
  have hy : y ∈ Submodule.span ℤ s := hs ▸ Submodule.mem_top
  change y ∈ T
  induction hy using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨z, hz⟩ := exists_one_add_sq_mul_pow_prime_pow_eq p b j
    exact ⟨z, by rw [← hz, additive_on_coprime_apply_pow hA (isCoprime_one_add_pow_succ_mul p 1 b), h0 b hb, mul_zero]⟩
  | zero => exact T.zero_mem
  | add a b _ _ ha hb => exact T.add_mem ha hb
  | smul n a _ ha => exact T.zsmul_mem ha n

private theorem additive_one_add_sq_mul_eq_zero (hp : p ≠ 0) (hA : ∀ x y, IsCoprime x (p : R) → IsCoprime y (p : R) → A (x * y) = A x + A y)
    (hε : ∀ ε > 0, ∃ M : ℕ, ∀ x, (p : R) ^ M ∣ x - 1 → ‖A x‖ < ε) {s : Set R}
    (hs : Submodule.span ℤ s = ⊤) (h0 : ∀ b ∈ s, A (1 + (p : R) ^ 2 * b) = 0) (y : R) : A (1 + (p : R) ^ 2 * y) = 0 := by
  have key : ∀ m : ℕ, ∃ w, A (1 + (p : R) ^ 2 * y) = A (1 + (p : R) ^ (m + 2) * w) := fun m => by
    induction m with
    | zero => exact ⟨y, rfl⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨z, hz⟩ := exists_additive_one_add_pow_mul_eq_zero hp hA hs h0 m (-w)
      refine ⟨z + (p : R) ^ (m + 1) * w * (-w + p * z), ?_⟩
      have := hA _ _ (isCoprime_one_add_pow_succ_mul p (m + 1) w) (isCoprime_one_add_pow_succ_mul p (m + 1) (-w + p * z))
      rw [hz, add_zero] at this
      rw [hw, ← this]; congr 1; ring
  by_contra e
  obtain ⟨M, hM⟩ := hε _ (norm_pos_iff.2 e)
  obtain ⟨w, hw⟩ := key M
  have := hM (1 + (p : R) ^ (M + 2) * w) ⟨(p : R) ^ 2 * w, by ring⟩
  rw [← hw] at this
  exact lt_irrefl _ this
end
section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {lg : ℂ_[p] → ℂ_[p]}

private theorem Cp_span_iff_isCoprime {x : 𝓞 K} : IsNonzeroCoprimeIdeal p (Ideal.span {x}) ↔ IsCoprime x (p : 𝓞 K) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [e, bot_sup_eq, Ideal.span_singleton_eq_top, ← map_natCast (algebraMap ℤ (𝓞 K)), isUnit_map_iff] at h
  exact (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_isUnit h

private theorem exists_pow_eq_one_add_sq_mul_of_isCoprime {x : 𝓞 K} (hx : IsCoprime x (p : 𝓞 K)) : ∃ N : ℕ, N ≠ 0 ∧ ∃ y, x ^ N = 1 + (p : 𝓞 K) ^ 2 * y := by
  have hp : Ideal.span {(p : 𝓞 K) ^ 2} ≠ ⊥ := by simpa using (Fact.out : p.Prime).ne_zero
  have := Ideal.finiteQuotientOfFreeOfNeBot _ hp
  obtain ⟨u, v, h⟩ := hx.pow_right (n := 2)
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K) ^ 2}) x) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ u) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-v, by rw [← h]; ring⟩
  obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite hu.unit)
  have e' := congrArg Units.val e
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, ← map_pow, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton] at e'
  obtain ⟨y, hy⟩ := e'
  exact ⟨N, hN.ne', y, by rw [← hy]; ring⟩

omit [NumberField K] in
private theorem norm_padicLog_one_add_sub_le (hl : IsPadicLogOnNormOne lg) (τ : K →+* ℂ_[p]) (k : ℕ) (y : 𝓞 K) : ‖(p : ℂ_[p]) ^ (k + 2) * τ y‖ ≤ (p : ℝ)⁻¹ ^ (k + 2) ∧
    ‖lg (τ ((1 + (p : 𝓞 K) ^ (k + 2) * y : 𝓞 K) : K)) - (p : ℂ_[p]) ^ (k + 2) * τ y‖ ≤ p * ((p : ℝ)⁻¹ ^ (k + 2)) ^ 2 := by
  have h1 : ‖(p : ℂ_[p]) ^ (k + 2) * τ y‖ ≤ (p : ℝ)⁻¹ ^ (k + 2) := by
    rw [norm_mul, norm_pow, padicComplex_norm_prime₇]
    exact mul_le_of_le_one_right (by positivity) (norm_embedding_ringOfIntegers_le_one₂ τ y)
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have e : τ ((1 + (p : 𝓞 K) ^ (k + 2) * y : 𝓞 K) : K) - 1 = (p : ℂ_[p]) ^ (k + 2) * τ y := by
    simp
  have h2 := hl.2 (τ ((1 + (p : 𝓞 K) ^ (k + 2) * y : 𝓞 K) : K)) (by
    rw [e, zpow_neg, zpow_ofNat, ← inv_pow]
    exact h1.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp) (by omega)))
  rw [e] at h2
  exact ⟨h1, h2.trans (by gcongr)⟩

private theorem tendsto_inv_prime_pow_add_two_zero : Tendsto (fun k : ℕ => (p : ℝ)⁻¹ ^ (k + 2)) atTop (𝓝 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)).comp (tendsto_add_atTop_nat 2)

private theorem exists_norm_sum_mul_padicLog_lt_of_pow_dvd (hl : IsPadicLogOnNormOne lg) (a : (K →+* ℂ_[p]) → ℂ_[p]) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ x : 𝓞 K, (p : 𝓞 K) ^ M ∣ x - 1 → ‖∑ τ : K →+* ℂ_[p], a τ * lg (τ x)‖ < ε := by
  have h := ((((tendsto_inv_prime_pow_add_two_zero (p := p)).pow 2).const_mul (p : ℝ)).add (tendsto_inv_prime_pow_add_two_zero (p := p))).const_mul (∑ τ, ‖a τ‖)
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds (a := ε) (by simpa using hε))).exists
  refine ⟨k + 2, fun x ⟨y, hy⟩ => lt_of_le_of_lt ?_ hk⟩
  obtain rfl : x = 1 + (p : 𝓞 K) ^ (k + 2) * y := by rw [← hy]; ring
  rw [Finset.sum_mul]
  refine norm_sum_le_of_le _ fun τ _ => ?_
  rw [norm_mul]
  gcongr
  obtain ⟨h1, h2⟩ := norm_padicLog_one_add_sub_le hl τ k y
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h2 h1)

private theorem coeff_eq_zero_of_sum_mul_padicLog_eq_zero (hl : IsPadicLogOnNormOne lg) (a : (K →+* ℂ_[p]) → ℂ_[p])
    (h : ∀ y : 𝓞 K, ∑ τ : K →+* ℂ_[p], a τ * lg (τ ((1 + (p : 𝓞 K) ^ 2 * y : 𝓞 K) : K)) = 0) : a = 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ y : 𝓞 K, ∑ τ : K →+* ℂ_[p], a τ * τ y = 0 := fun y => by
    have h1 := ((tendsto_inv_prime_pow_add_two_zero (p := p)).const_mul (p : ℝ)).const_mul (∑ τ, ‖a τ‖)
    rw [mul_zero, mul_zero] at h1
    refine norm_le_zero_iff.1 (ge_of_tendsto' h1 fun k => ?_)
    have h2 := h ((p : 𝓞 K) ^ k * y)
    rw [← mul_assoc, ← pow_add, add_comm 2 k] at h2
    have h3 : (p : ℂ_[p]) ^ (k + 2) * ∑ τ : K →+* ℂ_[p], a τ * τ y =
        -∑ τ : K →+* ℂ_[p], a τ * (lg (τ ((1 + (p : 𝓞 K) ^ (k + 2) * y : 𝓞 K) : K)) - (p : ℂ_[p]) ^ (k + 2) * τ y) := by
      simp only [mul_sub, Finset.sum_sub_distrib, h2, zero_sub, neg_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h4 : (p : ℝ)⁻¹ ^ (k + 2) * ‖∑ τ : K →+* ℂ_[p], a τ * τ y‖ ≤ (∑ τ, ‖a τ‖) * (p * ((p : ℝ)⁻¹ ^ (k + 2)) ^ 2) := by
      rw [← padicComplex_norm_prime₇, ← norm_pow, ← norm_mul, h3, norm_neg, norm_pow, padicComplex_norm_prime₇, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun τ _ => ?_
      rw [norm_mul]
      gcongr
      exact (norm_padicLog_one_add_sub_le hl τ k y).2
    refine le_of_mul_le_mul_left (h4.trans_eq (by ring)) (by positivity)
  have li := (linearIndependent_monoidHom (𝓞 K) ℂ_[p]).comp (fun τ : K →+* ℂ_[p] => ((τ.comp (algebraMap (𝓞 K) K) : 𝓞 K →+* ℂ_[p]) : 𝓞 K →* ℂ_[p]))
    (fun τ τ' e => IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun y => DFunLike.congr_fun e y))
  funext τ
  refine Fintype.linearIndependent_iff.1 li a ?_ τ
  funext y
  simpa using key y
end

theorem padicLogInjectivity_of_padicLog : PadicLogExistenceAndContinuity → LA := by
  intro _ p _ K _ _ lg A hl hA hε
  classical
  have hp := (Fact.out : p.Prime).ne_zero
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have hL : ∀ (a : (K →+* ℂ_[p]) → ℂ_[p]) (x y : 𝓞 K), IsCoprime x (p : 𝓞 K) → IsCoprime y (p : 𝓞 K) →
      ∑ τ : K →+* ℂ_[p], a τ * lg (τ ((x * y : 𝓞 K) : K)) = ∑ τ : K →+* ℂ_[p], a τ * lg (τ x) + ∑ τ : K →+* ℂ_[p], a τ * lg (τ y) := fun a x y hx hy => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← mul_add, ← hl.1 _ _ (norm_eq_one_of_Cp_span τ (Cp_span_iff_isCoprime.2 hx)) (norm_eq_one_of_Cp_span τ (Cp_span_iff_isCoprime.2 hy)), ← map_mul]
    rfl
  let F : ((K →+* ℂ_[p]) → ℂ_[p]) →ₗ[ℂ_[p]] (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℂ_[p]) :=
    { toFun := fun a i => ∑ τ : K →+* ℂ_[p], a τ * lg (τ ((1 + (p : 𝓞 K) ^ 2 * b i : 𝓞 K) : K))
      map_add' := fun a a' => funext fun i => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun a ha =>
    coeff_eq_zero_of_sum_mul_padicLog_eq_zero hl a (additive_one_add_sq_mul_eq_zero (A := fun x : 𝓞 K => ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) hp (hL a) (exists_norm_sum_mul_padicLog_lt_of_pow_dvd hl a) b.span_eq
      (by rintro _ ⟨i, rfl⟩; exact congrFun ha i))
  have hS : Function.Surjective F := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Embeddings.card, ← Module.finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank])).1 hF
  obtain ⟨a, ha⟩ := hS fun i => A (1 + (p : 𝓞 K) ^ 2 * b i)
  refine ⟨a, fun x hx => ?_, fun a' h' => hF (funext fun i => ?_)⟩
  · have hB : ∀ x y : 𝓞 K, IsCoprime x (p : 𝓞 K) → IsCoprime y (p : 𝓞 K) → (fun x : 𝓞 K => A x - ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) (x * y) =
        (fun x : 𝓞 K => A x - ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) x + (fun x : 𝓞 K => A x - ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) y := fun x y hx hy => by
      simp only
      rw [hL a x y hx hy, hA x y (Cp_span_iff_isCoprime.2 hx) (Cp_span_iff_isCoprime.2 hy)]; ring
    obtain ⟨N, hN, y, hy⟩ := exists_pow_eq_one_add_sq_mul_of_isCoprime (Cp_span_iff_isCoprime.1 hx)
    have h1 := additive_one_add_sq_mul_eq_zero (A := fun x : 𝓞 K => A x - ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) hp hB (fun ε h => by
      obtain ⟨M, hM⟩ := hε (ε / 2) (half_pos h)
      obtain ⟨M', hM'⟩ := exists_norm_sum_mul_padicLog_lt_of_pow_dvd hl a (ε / 2) (half_pos h)
      refine ⟨M + M', fun x hx => (norm_sub_le _ _).trans_lt ?_⟩
      have := hM x ((pow_dvd_pow _ (by omega)).trans hx)
      have := hM' x ((pow_dvd_pow _ (by omega)).trans hx)
      linarith) b.span_eq (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (congrFun ha i).symm) y
    have h2 := additive_on_coprime_apply_pow (A := fun x : 𝓞 K => A x - ∑ τ : K →+* ℂ_[p], a τ * lg (τ x)) hB (Cp_span_iff_isCoprime.1 hx) N
    rw [hy, h1] at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left (Nat.cast_ne_zero.2 hN))
  · rw [ha]
    exact (h' _ (Cp_span_iff_isCoprime.2 (isCoprime_one_add_pow_succ_mul p 1 (b i)))).symm
end ProPGrothendieck.MeasureValuedCocycles
