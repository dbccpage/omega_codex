import Mathlib

namespace AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
open Polynomial Filter Topology

section
variable {Ω : Type} [NormedField Ω]

theorem norm_coeff_prod_X_sub_C_le (R : ℝ) (hR : 1 ≤ R) (s : Multiset Ω) (hs : ∀ r ∈ s, ‖r‖ ≤ R) (i : ℕ) :
    ‖((s.map fun r => X - C r).prod).coeff i‖ ≤ 2 ^ Multiset.card s * R ^ Multiset.card s := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, mul_one, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hs' : ∀ r ∈ s, ‖r‖ ≤ R := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha : ‖a‖ ≤ R := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, Multiset.card_cons]
    have hP := fun j => ih hs' j
    set B : ℝ := 2 ^ Multiset.card s * R ^ Multiset.card s with hB
    have hpos : 0 ≤ B := by positivity
    have hBR : B ≤ B * R := by nlinarith
    have hgoal : B + B * R ≤ 2 ^ (Multiset.card s + 1) * R ^ (Multiset.card s + 1) := by
      rw [pow_succ, pow_succ]
      nlinarith
    rcases i with _ | i
    · rw [mul_sub, coeff_sub, coeff_mul_X_zero, zero_sub, norm_neg, coeff_mul_C, norm_mul]
      calc _ ≤ B * R := mul_le_mul (hP 0) ha (norm_nonneg _) hpos
        _ ≤ _ := by linarith
    · rw [coeff_mul_X_sub_C]
      calc _ ≤ ‖((s.map fun r => X - C r).prod).coeff i‖ +
            ‖((s.map fun r => X - C r).prod).coeff (i + 1) * a‖ := norm_sub_le _ _
        _ ≤ B + B * R := by
          rw [norm_mul]
          exact add_le_add (hP i) (mul_le_mul (hP _) ha (norm_nonneg _) hpos)
        _ ≤ _ := hgoal

theorem norm_coeff_le_leadingCoeff_mul_of_roots_le [IsAlgClosed Ω] (P : Polynomial Ω) (R : ℝ) (hR : 1 ≤ R) (hs : ∀ r ∈ P.roots, ‖r‖ ≤ R) (i : ℕ) :
    ‖P.coeff i‖ ≤ ‖P.leadingCoeff‖ * (2 ^ P.natDegree * R ^ P.natDegree) := by
  have hc := IsAlgClosed.card_roots_eq_natDegree (p := P)
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc]
  rw [coeff_C_mul, norm_mul, ← hc]
  exact mul_le_mul_of_nonneg_left (norm_coeff_prod_X_sub_C_le R hR _ hs i) (norm_nonneg _)
end

theorem exists_unbounded_roots_of_leadingCoeff_tendsto_zero {Ω : Type} [NormedField Ω] [IsAlgClosed Ω] (G : Polynomial (Polynomial Ω))
    (hG0 : G.leadingCoeff.eval 0 = 0) (i : ℕ) (hi : (G.coeff i).eval 0 ≠ 0)
    (η : ℕ → Ω) (𝒰 : Ultrafilter ℕ) (hη0 : ∀ N, η N ≠ 0) (hη : Tendsto η 𝒰 (𝓝 0)) :
    ∃ r : ℕ → Ω, (∀ᶠ N in (𝒰 : Filter ℕ), G.eval₂ (evalRingHom (η N)) (r N) = 0) ∧
      ∀ B : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), B < ‖r N‖ := by
  classical
  have hG : G ≠ 0 := by
    rintro rfl
    simp at hi
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG
  have hd : 0 < G.natDegree := by
    by_contra h0
    have h0 : G.natDegree = 0 := by omega
    have hi0 : i = 0 := by
      by_contra hne
      apply hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), eval_zero]
    apply hi
    have e : G.coeff 0 = G.leadingCoeff := by rw [leadingCoeff, h0]
    rw [hi0, e, hG0]
  let P : ℕ → Polynomial Ω := fun N => G.map (evalRingHom (η N))
  have hne : ∀ᶠ N in (𝒰 : Filter ℕ), G.leadingCoeff.eval (η N) ≠ 0 := by
    have hz : ∀ z ∈ G.leadingCoeff.roots.toFinset, ∀ᶠ N in (𝒰 : Filter ℕ), η N ≠ z := by
      intro z _
      by_cases hz : z = 0
      · exact Eventually.of_forall fun N => hz ▸ hη0 N
      · have e := (tendsto_order.1 (tendsto_norm_zero.comp hη)).2 ‖z‖ (norm_pos_iff.2 hz)
        refine e.mono fun N hN h => ?_
        simp only [Function.comp_apply] at hN
        rw [h] at hN
        exact lt_irrefl _ hN
    refine ((Filter.eventually_all_finset _).2 hz).mono fun N hN h => ?_
    exact hN (η N) (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h)) rfl
  have hcont : ∀ p : Polynomial Ω, Tendsto (fun N => p.eval (η N)) 𝒰 (𝓝 (p.eval 0)) :=
    fun p => (p.continuous.tendsto 0).comp hη
  set ε : ℝ := ‖(G.coeff i).eval 0‖ / 2 with hε
  have hε0 : 0 < ε := by
    have := norm_pos_iff.2 hi
    rw [hε]
    linarith
  have hci : ∀ᶠ N in (𝒰 : Filter ℕ), ε < ‖(G.coeff i).eval (η N)‖ :=
    (tendsto_order.1 ((continuous_norm.tendsto _).comp (hcont _))).1 ε (by
      have := norm_pos_iff.2 hi
      rw [hε]
      linarith)
  have hlc0 : Tendsto (fun N => ‖G.leadingCoeff.eval (η N)‖) 𝒰 (𝓝 0) := by
    have e := hcont G.leadingCoeff
    rw [hG0] at e
    exact tendsto_norm_zero.comp e
  have hP : ∀ N, G.leadingCoeff.eval (η N) ≠ 0 → (P N).natDegree = G.natDegree ∧
      (P N).leadingCoeff = G.leadingCoeff.eval (η N) ∧ (P N).coeff i = (G.coeff i).eval (η N) ∧
      (P N).roots ≠ 0 := by
    intro N hN
    have h1 : (P N).natDegree = G.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hN
    refine ⟨h1, leadingCoeff_map_of_leadingCoeff_ne_zero _ hN, coeff_map _ _, ?_⟩
    rw [← Multiset.card_pos, IsAlgClosed.card_roots_eq_natDegree, h1]
    exact hd
  let r : ℕ → Ω := fun N =>
    if h : (P N).roots ≠ 0 then (Multiset.exists_max_image (fun z => ‖z‖) h).choose else 0
  have hr : ∀ N, (P N).roots ≠ 0 → r N ∈ (P N).roots ∧ ∀ z ∈ (P N).roots, ‖z‖ ≤ ‖r N‖ := by
    intro N h
    simp only [r, dif_pos h]
    exact (Multiset.exists_max_image (fun z => ‖z‖) h).choose_spec
  refine ⟨r, hne.mono fun N hN => ?_, fun B => ?_⟩
  · have h4 := (hr N (hP N hN).2.2.2).1
    rw [← eval_map]
    exact (mem_roots'.1 h4).2
  · set B' := max B 1 with hB'
    have hB1 : 1 ≤ B' := le_max_right _ _
    have hsmall := (tendsto_order.1 hlc0).2 (ε / (2 ^ G.natDegree * B' ^ G.natDegree)) (by positivity)
    refine (hne.and (hci.and hsmall)).mono fun N ⟨h1, h2, h3⟩ => ?_
    obtain ⟨hdeg, hlcP, hcoef, hroots⟩ := hP N h1
    obtain ⟨-, hmax⟩ := hr N hroots
    set R := max 1 ‖r N‖ with hR
    have hz : ∀ z ∈ (P N).roots, ‖z‖ ≤ R := fun z hz => (hmax z hz).trans (le_max_right _ _)
    have key := norm_coeff_le_leadingCoeff_mul_of_roots_le (P N) R (le_max_left _ _) hz i
    rw [hcoef, hlcP, hdeg] at key
    have hK : ε < ε / (2 ^ G.natDegree * B' ^ G.natDegree) * (2 ^ G.natDegree * R ^ G.natDegree) :=
      lt_of_lt_of_le (h2.trans_le key) (mul_le_mul_of_nonneg_right h3.le (by positivity))
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hK
    have hK2 := lt_of_mul_lt_mul_left hK hε0.le
    have hK3 := lt_of_mul_lt_mul_left hK2 (by positivity : (0 : ℝ) ≤ 2 ^ G.natDegree)
    have hBR : B' < R := lt_of_pow_lt_pow_left₀ _ (by positivity) hK3
    rcases lt_max_iff.1 hBR with h | h
    · exact absurd h (not_lt.2 hB1)
    · exact (le_max_left B 1).trans_lt h

end AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas
