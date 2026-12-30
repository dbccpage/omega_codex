import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
open NumberField IsDedekindDomain Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
variable {F K : TotallyRealSubfield}

theorem rk_gen (A B : Type) [Field A] [Field B] [NumberField A] [NumberField B] [Algebra A B] :
    Module.finrank ℚ B / Module.finrank ℚ A = Module.finrank A B := by
  rw [← Module.finrank_mul_finrank ℚ A B, Nat.mul_div_cancel_left _ Module.finrank_pos]
theorem rk_eq (h : F ≤ K) : letI := (incl h).toAlgebra; rk F K = Module.finrank F.K K.K := by
  let _ := (incl h).toAlgebra
  exact rk_gen F.K K.K

theorem eIdx_eq (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : letI := (incl h).toAlgebra
    placeRamificationIdx h w = (finitePlaceBelow h w).asIdeal.ramificationIdx' w.asIdeal := rfl
theorem one_lt_residueCard₁₄ (v : TotallyRealFieldFinitePlace K) : 1 < qv v := by
  have := residueCard_pos₈ v
  have : qv v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega
theorem fIdx_eq (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : letI := (incl h).toAlgebra
    placeResidueDeg h w = (finitePlaceBelow h w).asIdeal.inertiaDeg' w.asIdeal := by
  let _ := (incl h).toAlgebra
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  rw [placeResidueDeg, show qv w = _ from Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal
    (finitePlaceBelow h w).asIdeal (finitePlaceBelow h w).isPrime (finitePlaceBelow h w).ne_bot]
  exact Nat.log_pow (one_lt_residueCard₁₄ _) _

set_option linter.deprecated false in
theorem sum_deg (h : F ≤ K) (v) : ∑ w ∈ above h v, deg h w = rk F K := by
  classical
  let _ := (incl h).toAlgebra
  rw [rk_eq h]
  rcases v with v | v
  · have := v.isMaximal
    rw [← Ideal.sum_ramification_inertia (𝓞 K.K) F.K K.K v.ne_bot]
    symm
    refine Finset.sum_bij (fun P hP => Sum.inl ⟨P, ?_, ?_⟩) ?_ ?_ ?_ ?_
    · exact ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).1 hP).1
    · have := ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).1 hP).2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
    · intro P hP
      rw [mem_above, below_inl]
      exact congrArg _ (HeightOneSpectrum.ext ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).1 hP).2.over.symm)
    · intro P _ Q _ e
      exact congrArg HeightOneSpectrum.asIdeal (Sum.inl.inj e)
    · rintro (w | w) hw <;> rw [mem_above] at hw
      · obtain rfl : finitePlaceBelow h w = v := Sum.inl.inj hw
        exact ⟨w.asIdeal, (IsDedekindDomain.mem_primesOverFinset_iff (finitePlaceBelow h w).ne_bot _).2 ⟨w.isPrime, ⟨rfl⟩⟩, rfl⟩
      · cases hw
    · intro P hP
      have e := ((IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).1 hP).2.over
      simp only [deg, Sum.elim_inl]
      rw [eIdx_eq, fIdx_eq]
      exact congrArg (fun p : Ideal (𝓞 F.K) => p.ramificationIdx' P * p.inertiaDeg' P) e
  · have := K.tr
    have : FaithfulSMul F.K K.K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap F.K K.K).injective
    rw [← InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank K.K v]
    have e : InfinitePlace.ramifiedPlacesOver K.K v = ∅ := Set.eq_empty_of_forall_notMem
      fun w hw => hw.2 ((IsTotallyReal.isReal w).isUnramified F.K)
    have e2 : (above h (.inr v) : Set (Pl K)) = Sum.inr '' InfinitePlace.unramifiedPlacesOver K.K v := by
      ext (w | w)
      · simp
      · simp only [Finset.mem_coe, mem_above, below_inr, Sum.inr.injEq, Set.mem_image,
          exists_eq_right]
        exact ⟨fun e => ⟨⟨e ▸ rfl⟩, (IsTotallyReal.isReal w).isUnramified F.K⟩,
          fun e => have := e.1; InfinitePlace.LiesOver.comap_eq w v⟩
    rw [e, Set.ncard_empty, ← Set.ncard_image_of_injective _ Sum.inr_injective, ← e2,
      Set.ncard_coe_finset, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl ?_
    rintro (w | w) hw
    · simp at hw
    · rfl

theorem unram (h : F ≤ K) : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, placeRamificationIdx h w = 1 := by
  let _ := (incl h).toAlgebra
  let _ := FractionRing.liftAlgebra (𝓞 F.K) (FractionRing (𝓞 K.K))
  have hd : differentIdeal (𝓞 F.K) (𝓞 K.K) ≠ ⊥ := differentIdeal_ne_bot
  refine (Ideal.finite_factors hd).subset fun w hw => ?_
  have : w.asIdeal.LiesOver (finitePlaceBelow h w).asIdeal := ⟨rfl⟩
  have := (finitePlaceBelow h w).isMaximal
  have := w.isPrime
  have h0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
    (finitePlaceBelow h w).ne_bot
  have h1 : (finitePlaceBelow h w).asIdeal.ramificationIdx' w.asIdeal ≠ 1 := hw
  simpa using pow_sub_one_dvd_differentIdeal (𝓞 F.K) w.asIdeal 2 (finitePlaceBelow h w).ne_bot
    (Ideal.dvd_iff_le.2 (Ideal.le_pow_of_le_ramificationIdx' (by omega)))
end SymmetricPowerDeduction.GlobalParameters₂
