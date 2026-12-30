import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ApproximationLemmas.SmallIrreducibleFactor

noncomputable section
namespace MumfordTateTateForms.LG

theorem resSmall (Q Q' : Polynomial ℤ) (s H : ℕ) (hQ : Irreducible Q) (hQ' : Irreducible Q') (d : 0 < Q.natDegree) (d' : 0 < Q'.natDegree)
    (e : Q.natDegree ≤ s) (e' : Q'.natDegree ≤ s) (c : ∀ k, |Q.coeff k| ≤ H) (c' : ∀ k, |Q'.coeff k| ≤ H) (na : ¬Associated Q Q') :
    ∃ (R : ℤ) (u v : Polynomial ℤ), R ≠ 0 ∧ u * Q + v * Q' = Polynomial.C R ∧ |R| ≤ (2 * s * H) ^ (2 * s) := by
  classical
  have hP : Q.IsPrimitive := hQ.isPrimitive d.ne'
  have hP' : Q'.IsPrimitive := hQ'.isPrimitive d'.ne'
  have hI : Irreducible (Q.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP).1 hQ
  have hcop : IsCoprime (Q.map (Int.castRingHom ℚ)) (Q'.map (Int.castRingHom ℚ)) := by
    rcases dvd_or_isCoprime _ _ hI with h | h
    · exact absurd (hQ.associated_of_dvd hQ'
        ((Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q Q' hP).2 h)) na
    · exact h
  have hm : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q
  have hm' : (Q'.map (Int.castRingHom ℚ)).natDegree = Q'.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) Q'
  have hR : Polynomial.resultant Q Q' Q.natDegree Q'.natDegree ≠ 0 := by
    intro h0
    have h1 := Polynomial.resultant_ne_zero _ _ hcop
    rw [hm, hm', Polynomial.resultant_map_map, h0, map_zero] at h1
    exact h1 rfl
  obtain ⟨u, v, -, -, huv⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Q Q'
    (m := Q.natDegree) (n := Q'.natDegree) le_rfl le_rfl (Or.inl d.ne')
  refine ⟨_, u, v, hR, by rw [← huv]; ring, ?_⟩
  have hH0 : (0 : ℤ) ≤ H := by exact_mod_cast Nat.zero_le H
  have hH1 : (1 : ℤ) ≤ H := by
    have := c Q.natDegree
    rw [Polynomial.coeff_natDegree] at this
    exact (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 hQ.ne_zero)).trans this
  have hent : ∀ i j, (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)
      (Polynomial.sylvester Q Q' Q.natDegree Q'.natDegree i j) ≤ H := by
    intro i j
    rw [AbsoluteValue.abs_apply]
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact c' _
      · simpa using hH0
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact c _
      · simpa using hH0
  have hdet := Matrix.det_le hent
  rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at hdet
  have hN : Q.natDegree + Q'.natDegree ≤ 2 * s := by omega
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hb : (1 : ℤ) ≤ 2 * s * H := by nlinarith
  have hf : ((Q.natDegree + Q'.natDegree).factorial : ℤ) ≤ ((2 * s : ℕ) : ℤ) ^ (Q.natDegree + Q'.natDegree) := by
    exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hN _)
  calc |Polynomial.resultant Q Q' Q.natDegree Q'.natDegree|
      ≤ ((Q.natDegree + Q'.natDegree).factorial : ℤ) * (H : ℤ) ^ (Q.natDegree + Q'.natDegree) := hdet
    _ ≤ ((2 * s : ℕ) : ℤ) ^ (Q.natDegree + Q'.natDegree) * (H : ℤ) ^ (Q.natDegree + Q'.natDegree) := by
        gcongr
    _ = (2 * s * H) ^ (Q.natDegree + Q'.natDegree) := by push_cast; ring
    _ ≤ (2 * s * H) ^ (2 * s) := pow_le_pow_right₀ hb hN

theorem padicComplex_norm_aeval_int_le_one {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (P : Polynomial ℤ) :
    ‖Polynomial.aeval x P‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => ?_)
  rw [zsmul_eq_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one ℂ_[p] _) (by positivity)
    (pow_le_one₀ (norm_nonneg _) hx)

theorem padicComplex_norm_aeval_eq_of_associated {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) {Q Q' : Polynomial ℤ}
    (h : Associated Q Q') : ‖Polynomial.aeval x Q‖ = ‖Polynomial.aeval x Q'‖ := by
  obtain ⟨u, rfl⟩ := h
  have h1 : ‖Polynomial.aeval x (u : Polynomial ℤ)‖ * ‖Polynomial.aeval x ((u⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have a := padicComplex_norm_aeval_int_le_one hx (u : Polynomial ℤ)
  have b := padicComplex_norm_aeval_int_le_one hx ((u⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ)
  have a0 := norm_nonneg (Polynomial.aeval x (u : Polynomial ℤ))
  have b0 := norm_nonneg (Polynomial.aeval x ((u⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ))
  have hu : ‖Polynomial.aeval x (u : Polynomial ℤ)‖ = 1 := le_antisymm a (by nlinarith)
  rw [map_mul, norm_mul, hu, mul_one]

theorem pow_le_abs_of_padicComplex_norm_le {p : ℕ} [Fact p.Prime] (R : ℤ) (hR : R ≠ 0) (N : ℕ)
    (h : ‖((R : ℤ) : ℂ_[p])‖ ≤ ((p : ℝ) ^ N)⁻¹) : (p : ℤ) ^ N ≤ |R| := by
  have h2 : ‖(R : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← norm_algebraMap' ℂ_[p] (R : ℚ_[p]), map_intCast]
    exact h
  have hd := (Padic.norm_int_le_pow_iff_dvd R N).1 h2
  exact_mod_cast Int.le_of_dvd (abs_pos.2 hR) ((dvd_abs _ _).2 hd)

theorem pow_lt_two_pow_cube_sub_one (s : ℕ) (hs : 12 ≤ s) :
    (2 * (s + 1) * 2 ^ (3 * (s + 1))) ^ (2 * (s + 1)) < 2 ^ (s ^ 3 - 1) := by
  have h1 : 2 * (s + 1) ≤ 2 ^ (s + 1) := by
    have := Nat.lt_two_pow_self (n := s)
    rw [pow_succ]; omega
  have key : (s + 1 + 3 * (s + 1)) * (2 * (s + 1)) + 2 ≤ s ^ 3 := by
    nlinarith [Nat.mul_le_mul hs (le_refl (s * s))]
  calc (2 * (s + 1) * 2 ^ (3 * (s + 1))) ^ (2 * (s + 1))
      ≤ (2 ^ (s + 1) * 2 ^ (3 * (s + 1))) ^ (2 * (s + 1)) := by gcongr
    _ = 2 ^ ((s + 1 + 3 * (s + 1)) * (2 * (s + 1))) := by rw [← pow_add, ← pow_mul]
    _ < 2 ^ (s ^ 3 - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem scaleProperty_holds : ScaleProperty := by
  intro p hp x hx ht
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp2
  rw [Filter.frequently_atTop]
  by_contra hne
  push_neg at hne
  obtain ⟨a, ha⟩ := hne
  have hQ : ∀ s, ∃ Q : Polynomial ℤ, max a 12 ≤ s → (Irreducible Q ∧ 0 < Q.natDegree ∧ Q.natDegree ≤ s ∧
      (∀ k, |Q.coeff k| ≤ 2 ^ (3 * s)) ∧ ‖Polynomial.aeval x Q‖ < ((p : ℝ) ^ (s ^ 3 - 1))⁻¹) := by
    intro s
    by_cases hs : max a 12 ≤ s
    · obtain ⟨Q, hQ⟩ := smallFactor p x s (by omega) (ha s (by omega))
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Q hQ using hQ
  have step : ∀ s, max a 12 ≤ s → Associated (Q s) (Q (s + 1)) := by
    intro s hs
    by_contra na
    obtain ⟨i1, d1, e1, c1, n1⟩ := hQ s hs
    obtain ⟨i2, d2, e2, c2, n2⟩ := hQ (s + 1) (by omega)
    obtain ⟨R, u, v, hR0, huv, hRb⟩ := resSmall (Q s) (Q (s + 1)) (s + 1) (2 ^ (3 * (s + 1))) i1 i2 d1 d2
      (by omega) e2
      (fun k => by push_cast; exact (c1 k).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
      (fun k => by push_cast; exact c2 k) na
    have hval := congrArg (Polynomial.aeval x) huv
    simp only [map_add, map_mul, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast, map_intCast] at hval
    have hE : ((p : ℝ) ^ ((s + 1) ^ 3 - 1))⁻¹ ≤ ((p : ℝ) ^ (s ^ 3 - 1))⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hp1.le
        (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 3) 1))
    have hnR : ‖((R : ℤ) : ℂ_[p])‖ ≤ ((p : ℝ) ^ (s ^ 3 - 1))⁻¹ := by
      rw [← hval]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (padicComplex_norm_aeval_int_le_one hx u)).trans n1.le
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (padicComplex_norm_aeval_int_le_one hx v)).trans (n2.le.trans hE)
    have norms_le_uniformBound := pow_le_abs_of_padicComplex_norm_le R hR0 _ hnR
    have A : ((2 * (s + 1) * 2 ^ (3 * (s + 1))) ^ (2 * (s + 1)) : ℤ) < 2 ^ (s ^ 3 - 1) := by
      exact_mod_cast pow_lt_two_pow_cube_sub_one s (by omega)
    have B : (2 : ℤ) ^ (s ^ 3 - 1) ≤ (p : ℤ) ^ (s ^ 3 - 1) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) _
    push_cast at hRb
    linarith
  have chain : ∀ t, Associated (Q (max a 12)) (Q (max a 12 + t)) := by
    intro t
    induction t with
    | zero => exact Associated.refl _
    | succ t ih => exact ih.trans (step _ (by omega))
  have hzero : Polynomial.aeval x (Q (max a 12)) = 0 := by
    by_contra hne
    have hc : 0 < ‖Polynomial.aeval x (Q (max a 12))‖ := norm_pos_iff.2 hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖Polynomial.aeval x (Q (max a 12))‖)⁻¹ hp1
    have hlt := (hQ (max a 12 + (n + 1)) (by omega)).2.2.2.2
    rw [← padicComplex_norm_aeval_eq_of_associated hx (chain (n + 1))] at hlt
    have hexp : n ≤ (max a 12 + (n + 1)) ^ 3 - 1 := by
      have : n + 1 ≤ (max a 12 + (n + 1)) ^ 3 :=
        le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
      omega
    have hpow : (p : ℝ) ^ n ≤ (p : ℝ) ^ ((max a 12 + (n + 1)) ^ 3 - 1) := pow_le_pow_right₀ hp1.le hexp
    have hgt : ((p : ℝ) ^ ((max a 12 + (n + 1)) ^ 3 - 1))⁻¹ < ‖Polynomial.aeval x (Q (max a 12))‖ := by
      rw [inv_lt_comm₀ (pow_pos (by linarith) _) hc]
      linarith
    linarith
  exact ht ⟨(Q (max a 12)).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 (hQ _ le_rfl).1.ne_zero,
    by rw [Polynomial.aeval_map_algebraMap]; exact hzero⟩

end MumfordTateTateForms.LG
