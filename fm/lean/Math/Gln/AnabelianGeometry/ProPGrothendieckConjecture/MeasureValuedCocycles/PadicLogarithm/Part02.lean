import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.IntegersOfSmallNorm

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField Filter Topology UniqueFactorizationMonoid

theorem padic_log_lemma_two_of_lemmas : PadicLogExistenceAndContinuity → LA → LL := by
  intro hG hA p _ K _ _ lg a τ₀ v₀ hl h₀ h
  classical
  obtain ⟨hc, hz, -⟩ := (hG p).2 lg hl
  have hp : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simpa using (Fact.out : p.Prime).ne_zero
  have key : ∀ x : 𝓞 K, IsNonzeroCoprimeIdeal p (Ideal.span {x}) → 0 = ∑ τ : K →+* ℂ_[p], (if IsPlaceOfEmbedding₃ τ v₀ then a τ else 0) * lg (τ x) := fun x hx => by
    have hy : ∀ M : ℕ, ∃ y : 𝓞 K, ∀ v : Ideal (𝓞 K), v.IsMaximal → (p : 𝓞 K) ∈ v → y - (if v = v₀ then x else 1) ∈ v ^ (M + 1) := fun M => by
      obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset) id (fun _ => M + 1)
        (fun v hv => prime_of_normalized_factor v (Multiset.mem_toFinset.1 hv)) (fun _ _ _ _ e => e) fun v => if v.1 = v₀ then x else 1
      exact ⟨y, fun v h1 h2 => hy v (Multiset.mem_toFinset.2 ((mem_normalizedFactors_iff_isMaximal_and_le hp).2 ⟨h1, (Ideal.span_singleton_le_iff_mem _).2 h2⟩))⟩
    choose y hy using hy
    have hn : ∀ M (v : Ideal (𝓞 K)), v.IsMaximal → (p : 𝓞 K) ∈ v → y M ∉ v := fun M v h1 h2 e => by
      have := v.sub_mem e (Ideal.pow_le_self (Nat.succ_ne_zero M) (hy M v h1 h2))
      rw [sub_sub_cancel] at this
      split_ifs at this
      · exact (idealCoprime_iff.1 hx).2 v h1 ((Ideal.span_singleton_le_iff_mem _).2 this) h2
      · exact h1.ne_top ((Ideal.eq_top_iff_one _).2 this)
    have hy' : ∀ M, IsNonzeroCoprimeIdeal p (Ideal.span {y M}) := fun M => idealCoprime_iff.2 ⟨fun e => hn M v₀ (isMaximal_and_prime_mem_of_embedding h₀).1 (isMaximal_and_prime_mem_of_embedding h₀).2 (by simp [Ideal.span_singleton_eq_bot.1 e]),
      fun v h1 e h2 => hn M v h1 h2 ((Ideal.span_singleton_le_iff_mem _).1 e)⟩
    refine tendsto_nhds_unique (l := atTop) (f := fun M => ∑ τ : K →+* ℂ_[p], a τ * lg (τ (y M))) ?_ (tendsto_finsetSum _ fun τ _ => ?_)
    · refine Metric.tendsto_atTop.2 fun ε hε => ?_
      obtain ⟨M, hM⟩ := h ε hε
      refine ⟨M, fun n hn => ?_⟩
      rw [dist_zero_right]
      refine hM _ (hy' n) fun v h1 h2 => or_iff_not_imp_left.2 fun e => ?_
      have := hy n v h1 h2
      rw [if_neg e] at this
      exact Ideal.pow_le_pow_right (by omega) this
    · have ho := Ov_olI_one τ
      generalize olI τ 1 one_pos = v at ho
      have h1 : ‖τ ((if v = v₀ then x else 1 : 𝓞 K) : K)‖ = 1 := by
        split_ifs
        · exact norm_eq_one_of_Cp_span τ hx
        · simp
      have h2 : Tendsto (fun M => τ (y M)) atTop (𝓝[{u | ‖u‖ = 1}] τ ((if v = v₀ then x else 1 : 𝓞 K) : K)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_atTop.2 fun ε hε => ?_, .of_forall fun M => norm_eq_one_of_Cp_span τ (hy' M)⟩
        obtain ⟨k, hk⟩ := exists_pow_norm_embedding_lt ho hε
        refine ⟨k, fun n hn => ?_⟩
        rw [dist_eq_norm, ← map_sub]
        exact hk _ (Ideal.pow_le_pow_right (by omega) (hy n v (isMaximal_and_prime_mem_of_embedding ho).1 (isMaximal_and_prime_mem_of_embedding ho).2))
      have h3 := ((hc _ h1).tendsto.comp h2).const_mul (a τ)
      by_cases e : v = v₀
      · rw [if_pos e] at h3
        rw [if_pos (e ▸ ho)]
        exact h3
      · have : lg (τ ((1 : 𝓞 K) : K)) = 0 := by simpa using (hz 1 norm_one).2 IsOfFinOrder.one
        rw [if_neg e, this, mul_zero] at h3
        rw [if_neg fun e' => e (ideal_of_embedding_unique ho e'), zero_mul]
        exact h3
  have := (hA p K lg (fun _ => 0) hl (by simp) fun ε hε => ⟨0, by simpa using hε⟩).unique (y₂ := 0) key (by simp)
  simpa [h₀] using congrFun this τ₀
end ProPGrothendieck.MeasureValuedCocycles
