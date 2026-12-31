import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.RestrictionCompatibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMapComparison

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Log

open MvPowerSeries Finset AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

theorem hasse_hasse_one (m : ℕ) (f : MvPowerSeries (Fin 1) R) :
    seriesHasseDeriv m (seriesHasseDeriv 1 f) = C ((m + 1 : ℕ) : R) * seriesHasseDeriv (m + 1) f := by
  ext t
  have hi : t + oneVarExponent m + oneVarExponent 1 = t + oneVarExponent (m + 1) := by rw [add_assoc, ← oneVarExponent_add]
  have hn : (t 0 + m).choose m * (t 0 + m + 1) = (m + 1) * (t 0 + (m + 1)).choose (m + 1) := by
    rw [show t 0 + (m + 1) = t 0 + m + 1 by omega, mul_comm, Nat.add_one_mul_choose_eq, mul_comm]
  rw [coeff_C_mul, seriesHasseDeriv_coeff, seriesHasseDeriv_coeff, seriesHasseDeriv_coeff, hi]
  simp only [Finsupp.add_apply, oneVarExponent_zero_apply, Nat.choose_one_right]
  have hc := congrArg (Nat.cast : ℕ → R) hn
  push_cast at hc ⊢
  linear_combination (coeff (t + oneVarExponent (m + 1)) f) * hc

theorem hasse_u_mul (m : ℕ) (g : MvPowerSeries (Fin 1) R) :
    seriesHasseDeriv (m + 1) (oneAddXSeries * g) = oneAddXSeries * seriesHasseDeriv (m + 1) g + seriesHasseDeriv m g := by
  ext t
  obtain ⟨k, rfl⟩ : ∃ k, t = oneVarExponent k := ⟨t 0, (oneVarExponent_apply t).symm⟩
  have hu : ∀ (n : ℕ) (h : MvPowerSeries (Fin 1) R),
      coeff (oneVarExponent (n + 1)) (oneAddXSeries * h) = coeff (oneVarExponent (n + 1)) h + coeff (oneVarExponent n) h := by
    intro n h
    rw [oneAddXSeries, add_mul, one_mul, map_add, coeff_oneVarExponent_succ_X_mul]
  have hu0 : ∀ h : MvPowerSeries (Fin 1) R,
      coeff (oneVarExponent 0) (oneAddXSeries * h) = coeff (oneVarExponent 0) h := by
    intro h
    rw [oneAddXSeries, add_mul, one_mul, map_add, coeff_oneVarExponent_zero_X_mul, add_zero]
  rw [map_add]
  conv_lhs => rw [seriesHasseDeriv_coeff, ← oneVarExponent_add, oneVarExponent_zero_apply,
    show k + (m + 1) = (k + m) + 1 by omega, hu]
  rcases k with _ | k
  · conv_rhs => rw [hu0, seriesHasseDeriv_coeff, seriesHasseDeriv_coeff]
    simp only [← oneVarExponent_add, oneVarExponent_zero_apply, zero_add, Nat.choose_self, Nat.cast_one]
    ring
  · conv_rhs => rw [hu, seriesHasseDeriv_coeff, seriesHasseDeriv_coeff, seriesHasseDeriv_coeff]
    simp only [← oneVarExponent_add, oneVarExponent_zero_apply]
    have hp := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_succ' (k + m + 1) m)
    push_cast at hp
    ring_nf at hp ⊢
    rw [hp]
    ring

lemma coeff_coeff_pow_mul_eq_zero_of_add_lt (P Q : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R)) (N : ℕ)
    (H : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R)) :
    ∀ n k, k + n < N →
      coeff (oneVarExponent k) (coeff (oneVarExponent n) ((C (X 0) * P + X 0 * Q) ^ N * H)) = 0 := by
  induction N generalizing H with
  | zero => intro n k h; omega
  | succ N ih =>
    intro n k h
    have e : (C (X 0) * P + X 0 * Q) ^ (N + 1) * H =
        C (X 0) * ((C (X 0) * P + X 0 * Q) ^ N * (P * H)) +
          X 0 * ((C (X 0) * P + X 0 * Q) ^ N * (Q * H)) := by ring
    rw [e, map_add, coeff_C_mul, map_add]
    have t1 : coeff (oneVarExponent k)
        (X 0 * coeff (oneVarExponent n) ((C (X 0) * P + X 0 * Q) ^ N * (P * H))) = 0 := by
      rcases k with _ | k
      · exact coeff_oneVarExponent_zero_X_mul _
      · rw [coeff_oneVarExponent_succ_X_mul]
        exact ih (P * H) n k (by omega)
    have t2 : coeff (oneVarExponent k)
        (coeff (oneVarExponent n) (X 0 * ((C (X 0) * P + X 0 * Q) ^ N * (Q * H)))) = 0 := by
      rcases n with _ | n
      · rw [coeff_oneVarExponent_zero_X_mul, map_zero]
      · rw [coeff_oneVarExponent_succ_X_mul]
        exact ih (Q * H) n k (by omega)
    rw [t1, t2, add_zero]

theorem iteratedPowerSeries_ringHom_ext
    (Φ Ψ : MvPowerSeries (Fin 1) R →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R))
    (P Q : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) R))
    (hC : ∀ a, Φ (C a) = Ψ (C a)) (hΦ : Φ (X 0) = C (X 0) * P + X 0 * Q)
    (hΨ : Ψ (X 0) = C (X 0) * P + X 0 * Q) : Φ = Ψ := by
  refine RingHom.ext fun f => MvPowerSeries.ext fun t => MvPowerSeries.ext fun s => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  obtain ⟨k, rfl⟩ : ∃ k, s = oneVarExponent k := ⟨s 0, (oneVarExponent_apply s).symm⟩
  set N := k + n + 1 with hN
  set F : MvPowerSeries (Fin 1) R := ∑ j ∈ range N, C (coeff (oneVarExponent j) f) * X 0 ^ j with hF
  have hdvd : X 0 ^ N ∣ f - F := by
    rw [X_pow_dvd_iff]
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = oneVarExponent j := ⟨m 0, (oneVarExponent_apply m).symm⟩
    simp only [oneVarExponent_zero_apply] at hm
    rw [map_sub, hF, map_sum, Finset.sum_eq_single j]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, sub_self]
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      exact fun h => hb ((oneVarExponent_inj _ _).mp h).symm
    · intro hj
      exact absurd (Finset.mem_range.mpr hm) hj
  obtain ⟨g, hg⟩ := hdvd
  have hf : f = F + X 0 ^ N * g := by rw [← hg]; ring
  have hFF : Φ F = Ψ F := by
    simp only [hF, map_sum, map_mul, map_pow, hC, hΦ, hΨ]
  have e1 : Φ f = Φ F + (C (X 0) * P + X 0 * Q) ^ N * Φ g := by
    calc Φ f = Φ (F + X 0 ^ N * g) := congrArg Φ hf
      _ = _ := by rw [map_add, map_mul, map_pow, hΦ]
  have e2 : Ψ f = Ψ F + (C (X 0) * P + X 0 * Q) ^ N * Ψ g := by
    calc Ψ f = Ψ (F + X 0 ^ N * g) := congrArg Ψ hf
      _ = _ := by rw [map_add, map_mul, map_pow, hΨ]
  rw [e1, e2, hFF, map_add, map_add, map_add, map_add,
    coeff_coeff_pow_mul_eq_zero_of_add_lt P Q N (Φ g) n k (by omega), coeff_coeff_pow_mul_eq_zero_of_add_lt P Q N (Ψ g) n k (by omega)]

theorem addTaylor_C (a : R) : addTaylor (C a : MvPowerSeries (Fin 1) R) = C (C a) := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  have hCa : (C a : MvPowerSeries (Fin 1) R) = monomial (oneVarExponent 0) a := by
    rw [show oneVarExponent 0 = 0 from Finsupp.single_zero _, monomial_zero_eq_C_apply]
  rw [addTaylor_coeff, oneVarExponent_zero_apply, coeff_C, hCa, seriesHasseDeriv_monomial]
  rcases n with _ | n
  · simp
  · rw [Nat.choose_eq_zero_of_lt (show 0 < n + 1 by omega)]
    simp

theorem addTaylor_X : addTaylor (X 0 : MvPowerSeries (Fin 1) R) = C (X 0) + X 0 := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [addTaylor_coeff, oneVarExponent_zero_apply, map_add, coeff_C, coeff_X, X_def (R := R),
    seriesHasseDeriv_monomial]
  rcases n with _ | _ | n
  · have h01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [oneVarExponent, h01]
  · simp [oneVarExponent]
  · rw [Nat.choose_eq_zero_of_lt (show 1 < n + 1 + 1 by omega)]
    simp [oneVarExponent]

end Ring

section Field

variable {K : Type} [Field K] [CharZero K]

lemma L_coeff (I : Fin 1 →₀ ℕ) :
    coeff I (logOneAddSeries : MvPowerSeries (Fin 1) K) =
      if I 0 = 0 then 0 else (-1 : K) ^ (I 0 + 1) / (I 0 : K) := rfl

lemma hL1_coeff (k : ℕ) :
    coeff (oneVarExponent k) (seriesHasseDeriv 1 (logOneAddSeries : MvPowerSeries (Fin 1) K)) = (-1) ^ k := by
  rw [seriesHasseDeriv_coeff, ← oneVarExponent_add, L_coeff]
  simp only [oneVarExponent_zero_apply, Nat.choose_one_right]
  rw [if_neg (Nat.succ_ne_zero k)]
  have hk : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hk, mul_one, pow_succ, pow_succ]
  ring

theorem u_hL1 : (oneAddXSeries : MvPowerSeries (Fin 1) K) * seriesHasseDeriv 1 logOneAddSeries = 1 := by
  ext t
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [oneAddXSeries, add_mul, one_mul, map_add, coeff_one]
  rcases n with _ | n
  · rw [coeff_oneVarExponent_zero_X_mul, hL1_coeff, if_pos (Finsupp.single_zero _)]
    simp
  · rw [coeff_oneVarExponent_succ_X_mul, hL1_coeff, hL1_coeff, if_neg (by simp [oneVarExponent])]
    ring

theorem u_pow_hasse_L (m : ℕ) :
    (oneAddXSeries : MvPowerSeries (Fin 1) K) ^ (m + 1) * seriesHasseDeriv (m + 1) logOneAddSeries =
      C ((-1) ^ m / ((m + 1 : ℕ) : K)) := by
  induction m with
  | zero =>
    rw [zero_add, pow_one, u_hL1, pow_zero, Nat.cast_one, div_one, map_one]
  | succ m ih =>
    have h0 := congrArg (seriesHasseDeriv (m + 1)) (u_hL1 (K := K))
    rw [hasse_u_mul, hasse_hasse_one, hasse_hasse_one,
      seriesHasseDeriv_one_pos _ (Nat.succ_pos m)] at h0
    have h1 : C (((m + 1 + 1 : ℕ) : K)) *
        (oneAddXSeries ^ (m + 1 + 1) * seriesHasseDeriv (m + 1 + 1) (logOneAddSeries : MvPowerSeries (Fin 1) K)) =
        -(C ((m + 1 : ℕ) : K) * C ((-1) ^ m / ((m + 1 : ℕ) : K))) := by
      rw [← ih]
      linear_combination oneAddXSeries ^ (m + 1) * h0
    have hne : ((m + 1 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hne' : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    calc (oneAddXSeries : MvPowerSeries (Fin 1) K) ^ (m + 1 + 1) * seriesHasseDeriv (m + 1 + 1) logOneAddSeries
        = C (((m + 1 + 1 : ℕ) : K)⁻¹) * (C (((m + 1 + 1 : ℕ) : K)) *
            (oneAddXSeries ^ (m + 1 + 1) * seriesHasseDeriv (m + 1 + 1) logOneAddSeries)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
      _ = C ((-1) ^ (m + 1) / ((m + 1 + 1 : ℕ) : K)) := by
          rw [h1, ← map_mul, ← map_neg, ← map_mul]
          congr 1
          field_simp
          ring

theorem logOneAddSeries_addition_formula :
    hasseMulTaylor (logOneAddSeries : MvPowerSeries (Fin 1) K) =
      C logOneAddSeries + map (C : K →+* MvPowerSeries (Fin 1) K) logOneAddSeries := by
  ext t : 1
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [De'_coeff, oneVarExponent_zero_apply, map_add, coeff_C, coeff_map]
  rcases n with _ | m
  · simp [L_coeff, seriesHasseDeriv_zero]
  · rw [u_pow_hasse_L, if_neg (by simp [oneVarExponent]), zero_add, L_coeff]
    congr 1
    simp only [oneVarExponent_zero_apply]
    rw [if_neg (Nat.succ_ne_zero m)]
    ring

theorem scaledLogSubst_taylor_formula (p n : ℕ) (g : MvPowerSeries (Fin 1) K) :
    hasseMulTaylor (scaledLogSubst p n g) =
      subst (fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) (C ((p : K) ^ n) * logOneAddSeries))
        (map (scaledLogSubst p n) (addTaylor g)) := by
  set v : MvPowerSeries (Fin 1) K := C ((p : K) ^ n) * logOneAddSeries with hv
  have hv0 : constantCoeff v = 0 := logOneAddSeries_smul_const _
  obtain ⟨L', hL'⟩ : (X 0 : MvPowerSeries (Fin 1) K) ∣ v := X_dvd_iff.mpr fun m hm => by
    have : m = 0 := Finsupp.ext fun i => by fin_cases i; simpa using hm
    rw [this, coeff_zero_eq_constantCoeff_apply, hv0]
  have hs : HasSubst (fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) v) :=
    hasSubst_of_constantCoeff_zero fun _ => by rw [constantCoeff_map, hv0, map_zero]
  have hks : ∀ a : K, scaledLogSubst p n (C a) = C a := fun a => by rw [scaledLogSubst_apply, subst_C]
  have hkX : scaledLogSubst p n (X 0) = v := by rw [scaledLogSubst_apply, subst_X (hasSubst_scaledLogFamily₂ p n)]; rfl
  have hDv : hasseMulTaylor v = C v + map (C : K →+* MvPowerSeries (Fin 1) K) v := by
    rw [hv, map_mul, De'_C, logOneAddSeries_addition_formula]
    simp only [map_mul, map_C]
    ring
  have hform : C v + map (C : K →+* MvPowerSeries (Fin 1) K) v =
      C (X 0) * C L' + X 0 * map (C : K →+* MvPowerSeries (Fin 1) K) L' := by
    rw [hL', map_mul, map_mul, map_X]
  let σ : MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) K) →+*
      MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) K) :=
    { toFun := subst (fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) v)
      map_one' := by
        simpa using subst_C (a := fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) v)
          (1 : MvPowerSeries (Fin 1) K)
      map_mul' := subst_mul hs
      map_zero' := by
        simpa using subst_C (a := fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) v)
          (0 : MvPowerSeries (Fin 1) K)
      map_add' := subst_add hs }
  let Ψ : MvPowerSeries (Fin 1) K →+* MvPowerSeries (Fin 1) (MvPowerSeries (Fin 1) K) :=
    σ.comp ((MvPowerSeries.map (scaledLogSubst p n)).comp addTaylor)
  have hΨ : ∀ g, Ψ g = subst (fun _ : Fin 1 => map (C : K →+* MvPowerSeries (Fin 1) K) v)
      (map (scaledLogSubst p n) (addTaylor g)) := fun g => rfl
  have key : hasseMulTaylor.comp (scaledLogSubst p n) = Ψ := by
    refine iteratedPowerSeries_ringHom_ext _ _ (C L') (map (C : K →+* MvPowerSeries (Fin 1) K) L')
      (fun a => ?_) ?_ ?_
    · rw [RingHom.comp_apply, hks, De'_C, hΨ, addTaylor_C, map_C, hks, subst_C]
    · rw [RingHom.comp_apply, hkX, hDv, hform]
    · rw [hΨ, addTaylor_X, map_add, map_C, map_X, hkX, subst_add hs, subst_C, subst_X hs, hform]
  have h := RingHom.congr_fun key g
  rw [RingHom.comp_apply, hΨ] at h
  exact h


theorem expMulLog_addition_formula (c : K) :
    hasseMulTaylor (expMulLog c) = C (expMulLog c) * map (C : K →+* MvPowerSeries (Fin 1) K) (expMulLog c) := by
  have hS0 := scaledLogSubst_taylor_formula (K := K) 1 0
  have e1 : scaledLogSubst 1 0 (expScaledSeriesOneVar c) = expMulLog c := by
    rw [scaledLogSubst_apply]
    exact (expScaledSeriesOneVar_subst (((1 : ℕ) : K) ^ 0) c).trans (by rw [pow_zero, one_mul])
  have hs : HasSubst
      (fun _ : Fin 1 => C (((1 : ℕ) : K) ^ 0) * (logOneAddSeries : MvPowerSeries (Fin 1) K)) :=
    hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _
  have hks : (scaledLogSubst 1 0).comp (C : K →+* MvPowerSeries (Fin 1) K) = C :=
    RingHom.ext fun r => by rw [RingHom.comp_apply, scaledLogSubst_apply, subst_C]
  have h2 := map_subst hs (h := (C : K →+* MvPowerSeries (Fin 1) K)) (expScaledSeriesOneVar c)
  rw [expScaledSeriesOneVar_subst, pow_zero, one_mul] at h2
  conv_lhs => rw [← e1, hS0, addTaylor_ex,
    map_mul (MvPowerSeries.map (scaledLogSubst 1 0)) (C (expScaledSeriesOneVar c)) (MvPowerSeries.map C (expScaledSeriesOneVar c)), map_C,
    MvPowerSeries.map_map, hks, subst_mul (hs.map _), subst_C, e1]
  rw [h2, pow_zero]

end Field

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Log
