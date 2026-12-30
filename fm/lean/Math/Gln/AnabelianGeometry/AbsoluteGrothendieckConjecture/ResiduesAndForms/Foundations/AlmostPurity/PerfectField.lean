import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Statement

open scoped NNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

section
variable {L : Type*} [Field L] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]

theorem exists_trG_ne_zero [FaithfulSMul G L] : ∃ x : L, trG G x ≠ 0 := by
  by_contra hall
  push Not at hall
  let f : G → (L →* L) := fun g => MulSemiringAction.toRingHom G L g
  have hf : Function.Injective f := by
    intro g h hgh
    apply FaithfulSMul.eq_of_smul_eq_smul (α := L)
    intro x
    have := DFunLike.congr_fun hgh x
    simpa [f] using this
  have hli := (linearIndependent_monoidHom L L).comp f hf
  rw [Fintype.linearIndependent_iff] at hli
  have h1 := hli (fun _ => 1) (by
    funext x
    simpa [f, trG] using hall x)
  exact one_ne_zero (h1 1)

theorem trG_mul_of_invariant (c x : L) (hc : ∀ g : G, g • c = c) : trG G (c * x) = c * trG G x := by
  simp only [trG, smul_mul', hc, Finset.mul_sum]

end

theorem exists_integral_lt_valuation_trace_of_perfect (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (c : ℝ≥0) (hc : c < 1) :
    ∃ x : L, v x ≤ 1 ∧ c < v (trG G x) := by
  obtain ⟨x0, hx0⟩ := exists_trG_ne_zero G (L := L)
  have hint : ∃ x1 : L, v x1 ≤ 1 ∧ trG G x1 ≠ 0 := by
    by_cases h1 : v x0 ≤ 1
    · exact ⟨x0, h1, hx0⟩
    · push Not at h1
      have hx0ne : x0 ≠ 0 := by rintro rfl; simp at h1
      set N : L := ∏ g : G, g • x0 with hN
      have hInvariantUnderN : ∀ g : G, g • N = N := by
        intro g
        rw [hN, Finset.smul_prod']
        simp only [smul_smul]
        exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
      have hvN : v N = v x0 ^ Fintype.card G := by
        rw [hN, map_prod]; simp [hv]
      have hNne : N ≠ 0 := by
        intro h0; rw [h0, map_zero] at hvN
        exact (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hx0ne)) hvN.symm
      refine ⟨N⁻¹ * x0, ?_, ?_⟩
      · rw [map_mul, map_inv₀, hvN]
        have hc1 : 1 ≤ Fintype.card G := Fintype.card_pos
        have : v x0 ≤ v x0 ^ Fintype.card G := le_self_pow₀ h1.le (by omega)
        have hpos : 0 < v x0 ^ Fintype.card G := pow_pos (lt_trans zero_lt_one h1) _
        rw [inv_mul_le_iff₀ hpos, mul_one]; exact this
      · rw [trG_mul_of_invariant G _ _ (fun g => by rw [smul_inv'', hInvariantUnderN])]
        exact mul_ne_zero (inv_ne_zero hNne) hx0
  obtain ⟨x1, hx1, hx1t⟩ := hint
  have ht0 : 0 < v (trG G x1) := (Valuation.pos_iff v).2 hx1t
  have hlim : Filter.Tendsto (fun n : ℕ => c ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ((by positivity)) hc
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds ht0)).exists
  let ψ := (iterateFrobeniusEquiv L p n).symm
  have hψ : ∀ y : L, ψ y ^ p ^ n = y := fun y => by
    rw [← iterateFrobeniusEquiv_def]; exact RingEquiv.apply_symm_apply _ y
  have hψg : ∀ (g : G) (y : L), g • ψ y = ψ (g • y) := by
    intro g y
    apply (iterateFrobeniusEquiv L p n).injective
    rw [iterateFrobeniusEquiv_def, iterateFrobeniusEquiv_def, ← smul_pow', hψ, hψ]
  have hvψ : ∀ y : L, v (ψ y) ^ p ^ n = v y := fun y => by rw [← map_pow, hψ]
  refine ⟨ψ x1, ?_, ?_⟩
  · by_contra hgt; push Not at hgt
    have : 1 < v (ψ x1) ^ p ^ n := one_lt_pow₀ hgt (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [hvψ] at this; exact absurd hx1 (not_le.2 this)
  · have htr : trG G (ψ x1) = ψ (trG G x1) := by
      simp only [trG, map_sum, hψg]
    rw [htr]
    by_contra hle; push Not at hle
    have h2 : v (trG G x1) ≤ c ^ p ^ n := by
      rw [← hvψ]; exact pow_le_pow_left₀ (by positivity) hle _
    have h3 : c ^ p ^ n ≤ c ^ n :=
      pow_le_pow_of_le_one ((by positivity)) hc.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    exact absurd (h2.trans h3) (not_le.2 hn)

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
