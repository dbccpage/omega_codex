import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ApproximationLemmas.SeparatedSets

noncomputable section
namespace MumfordTateTateForms.LG

theorem coeff_sum_fin_monomial_int {Λ : ℕ} (c : Fin Λ → ℤ) (n : ℕ) :
    (∑ j : Fin Λ, Polynomial.monomial (j : ℕ) (c j)).coeff n = if h : n < Λ then c ⟨n, h⟩ else 0 := by
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e
      exact hb (Fin.ext e)
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro e
    exact h (by rw [← e]; exact b.isLt)

theorem singleForm_holds : SingleFormStatement := by
  classical
  unfold SingleFormStatement
  intro p _ k x s ρ₀ ρ Λ D hfin hxk hx1 hfree hΛ hcount
  haveI := hfin
  unfold Free at hfree
  have hpp : 0 < p := (Fact.out : p.Prime).pos
  have hρ : ρ₀ ≤ ρ := by
    by_contra h
    push_neg at h
    have h1 : p ^ (Module.finrank ℚ_[p] k * ρ) ≤ p ^ (Module.finrank ℚ_[p] k * ρ₀) :=
      Nat.pow_le_pow_right hpp (Nat.mul_le_mul_left _ h.le)
    exact lt_irrefl _ (h1.trans_lt ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans_lt hcount))
  obtain ⟨m, rfl⟩ : ∃ m, ρ = ρ₀ + m := ⟨ρ - ρ₀, by omega⟩
  obtain ⟨A, hAcard, hAk, hAsep⟩ := sepSet p k m
  have hcA : 2 ^ ((s + 2) * Λ * D) < A.card := by
    rw [hAcard]
    rw [Nat.mul_add, pow_add, mul_comm (2 ^ ((s + 2) * Λ * D))] at hcount
    exact lt_of_mul_lt_mul_left hcount (Nat.zero_le _)
  have hApos : 0 < A.card ^ D := by
    rw [hAcard]
    exact pow_pos (pow_pos hpp _) _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp
  let Cs : Finset (Fin D × Fin Λ → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(2 ^ s : ℤ)) (2 ^ s)
  have hC : Cs.card ≤ 2 ^ ((s + 2) * Λ * D) := by
    have e : (Finset.Icc (-(2 ^ s : ℤ)) (2 ^ s)).card = 2 * 2 ^ s + 1 := by
      rw [Int.card_Icc]
      have : (2 ^ s + 1 - -(2 ^ s : ℤ)) = ((2 * 2 ^ s + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      exact Int.toNat_natCast _
    simp only [Cs, Fintype.card_piFinset, e, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    calc (2 * 2 ^ s + 1) ^ (D * Λ) ≤ (2 ^ (s + 2)) ^ (D * Λ) :=
          Nat.pow_le_pow_left (by
            rw [pow_succ, pow_succ]
            have := Nat.one_le_two_pow (n := s)
            omega) _
      _ = 2 ^ ((s + 2) * Λ * D) := by
          rw [← pow_mul]
          congr 1
          ring
  let S : (Fin D → ℂ_[p]) → (Fin D × Fin Λ → ℤ) → ℂ_[p] := fun θ c => ∑ a, θ a.1 * c a * x ^ (a.2 : ℕ)
  let bad : (Fin D × Fin Λ → ℤ) → Finset (Fin D → A) := fun c =>
    Finset.univ.filter fun θ => ‖S (fun t => (θ t : ℂ_[p])) c‖ ≤ ((p : ℝ) ^ (ρ₀ + m))⁻¹
  have hbad : ∀ c ∈ Cs, c ≠ 0 → (bad c).card * A.card ≤ A.card ^ D := by
    intro c hc hc0
    obtain ⟨⟨i, j0⟩, ha0⟩ := Function.ne_iff.mp hc0
    let P : Polynomial ℤ := ∑ j : Fin Λ, Polynomial.monomial (j : ℕ) (c (i, j))
    have hco : P.coeff j0 = c (i, j0) := by
      simp only [P]
      rw [coeff_sum_fin_monomial_int, dif_pos j0.isLt]
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at hco
      exact ha0 hco.symm
    have hPdeg : P.natDegree ≤ s := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp only [P]
      rw [coeff_sum_fin_monomial_int, dif_neg (by omega)]
    have hPc : ∀ n, |P.coeff n| ≤ 2 ^ s := by
      intro n
      simp only [P]
      rw [coeff_sum_fin_monomial_int]
      split_ifs with h
      · exact abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc _))
      · simp
    have hPx := hfree P hP0 hPdeg hPc
    have haev : Polynomial.aeval x P = ∑ j : Fin Λ, (c (i, j) : ℂ_[p]) * x ^ (j : ℕ) := by
      simp only [P, map_sum, Polynomial.aeval_monomial, eq_intCast]
    have hS : ∀ θ : Fin D → A, S (fun t => (θ t : ℂ_[p])) c =
        ∑ i', (θ i' : ℂ_[p]) * ∑ j : Fin Λ, (c (i', j) : ℂ_[p]) * x ^ (j : ℕ) := by
      intro θ
      simp only [S, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
    have key : ∀ θ θ' : Fin D → A, θ ∈ bad c → θ' ∈ bad c → (∀ j, j ≠ i → θ j = θ' j) → θ = θ' := by
      intro θ θ' h1 h2 hj
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hdiff : S (fun t => (θ t : ℂ_[p])) c - S (fun t => (θ' t : ℂ_[p])) c =
          ((θ i : ℂ_[p]) - θ' i) * Polynomial.aeval x P := by
        rw [hS, hS, ← Finset.sum_sub_distrib, Finset.sum_eq_single i, haev, sub_mul]
        · intro b _ hb
          rw [hj b hb, sub_self]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hle : ‖((θ i : ℂ_[p]) - θ' i) * Polynomial.aeval x P‖ ≤ ((p : ℝ) ^ (ρ₀ + m))⁻¹ := by
        rw [← hdiff, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        rw [norm_neg]
        exact max_le h1 h2
      have hθi : ‖(θ i : ℂ_[p]) - θ' i‖ ≤ ((p : ℝ) ^ m)⁻¹ := by
        rw [norm_mul] at hle
        have hpos : (0 : ℝ) < ((p : ℝ) ^ ρ₀)⁻¹ := inv_pos.mpr (pow_pos hp0 _)
        have h3 : ‖(θ i : ℂ_[p]) - θ' i‖ * ((p : ℝ) ^ ρ₀)⁻¹ ≤ ((p : ℝ) ^ m)⁻¹ * ((p : ℝ) ^ ρ₀)⁻¹ := by
          calc _ ≤ ‖(θ i : ℂ_[p]) - θ' i‖ * ‖Polynomial.aeval x P‖ :=
                mul_le_mul_of_nonneg_left hPx (norm_nonneg _)
            _ ≤ ((p : ℝ) ^ (ρ₀ + m))⁻¹ := hle
            _ = _ := by rw [pow_add, mul_inv, mul_comm]
        exact le_of_mul_le_mul_right h3 hpos
      have he := hAsep _ (θ i).2 _ (θ' i).2 hθi
      funext j
      by_cases hji : j = i
      · subst hji
        exact Subtype.ext he
      · exact hj j hji
    have hinj : ((bad c) ×ˢ (Finset.univ : Finset A)).card ≤ (Finset.univ : Finset (Fin D → A)).card := by
      refine Finset.card_le_card_of_injOn (fun q => Function.update q.1 i q.2) (fun _ _ => Finset.mem_univ _) ?_
      rintro ⟨θ, a⟩ hq ⟨θ', a'⟩ hq' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hq hq'
      have ha : a = a' := by
        have := congrFun he i
        simpa using this
      have hθ : θ = θ' := key θ θ' hq.1 hq'.1 fun j hj => by
        have := congrFun he j
        simpa [Function.update_apply, hj] using this
      rw [ha, hθ]
    simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe] using hinj
  have hex : ∃ θ : Fin D → A, ∀ c ∈ Cs, c ≠ 0 → θ ∉ bad c := by
    by_contra hne
    push_neg at hne
    have hsub : (Finset.univ : Finset (Fin D → A)) ⊆ (Cs.filter (· ≠ 0)).biUnion bad := by
      intro θ _
      obtain ⟨c, hc, hc0, hθ⟩ := hne θ
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hc0⟩, hθ⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Cs.filter (· ≠ 0)) (t := bad)
    have h3 : (∑ c ∈ Cs.filter (· ≠ 0), (bad c).card) * A.card ≤ (Cs.filter (· ≠ 0)).card * A.card ^ D := by
      rw [Finset.sum_mul]
      calc _ ≤ ∑ c ∈ Cs.filter (· ≠ 0), A.card ^ D := Finset.sum_le_sum fun c hc => by
              rw [Finset.mem_filter] at hc
              exact hbad c hc.1 hc.2
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h4 : (Cs.filter (· ≠ 0)).card ≤ Cs.card := Finset.card_filter_le _ _
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h1
    have h5 : A.card ^ D * A.card ≤ Cs.card * A.card ^ D :=
      (Nat.mul_le_mul_right _ (h1.trans h2)).trans (h3.trans (Nat.mul_le_mul_right _ h4))
    have h6 : Cs.card * A.card ^ D < A.card * A.card ^ D := mul_lt_mul_of_pos_right (hC.trans_lt hcA) hApos
    rw [mul_comm (A.card ^ D)] at h5
    exact lt_irrefl _ (h5.trans_lt h6)
  obtain ⟨θ, hθ⟩ := hex
  refine ⟨fun t => (θ t : ℂ_[p]), fun t => hAk _ (θ t).2, fun c hc hS' => ?_⟩
  by_contra hc0
  have hcC : c ∈ Cs := Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr (abs_le.mp (hc a))
  exact hθ c hcC hc0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)

end MumfordTateTateForms.LG
