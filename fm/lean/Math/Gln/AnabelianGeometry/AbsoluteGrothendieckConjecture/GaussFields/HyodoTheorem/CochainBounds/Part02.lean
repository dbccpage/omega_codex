import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CochainBounds.Part01

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem HyB_at_of [IsUltrametricDist CC] [CharZero CC] (S : gaussFieldSetting p CC) (m0 : ℕ)
    (hR : hasComponentMapAtLevel S m0) (hAx : ∀ ε r κ, isKummerData S ε r κ → axLemmaTowerLimit S r κ) :
    HyodoKummerIndependenceAt S ((m0 : ℝ) + 2 - Real.logb p ‖S.de‖) := by
  intro ε r κ hK β x' k hβ hyp j
  obtain ⟨s, R, hs, -, hRadd, hRs, hRF, hRde⟩ := hR ε r κ hK
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = (p : ℝ) ^ (-(k : ℝ)) := ⟨_, rfl⟩
  rw [← he_def] at hyp
  have he : 0 ≤ e := he_def ▸ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp1' : (p : ℝ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).one_lt.ne'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hee : e ≤ (p : ℝ) ^ 2 * e := le_mul_of_one_le_left he (one_le_pow₀ hp1)
  have hoo : ∀ σ ∈ kummerKernel S κ, ‖σ.1 x' - x'‖ ≤ e := by
    intro σ hσ
    have h := hyp σ
    have h0 : ∑ i, β i * S.zp (κ i σ) = 0 := by
      simp [mem_Goo.1 hσ]
    rw [h0, zero_sub, norm_neg] at h
    exact h
  obtain ⟨x'', hx''m, hx''⟩ := hAx ε r κ hK x' e hoo
  have hsj : ∑ i, β i * S.zp (κ i (s j)) = β j * (p : CC) ^ m0 := by
    rw [Finset.sum_eq_single j]
    · rw [hs, if_pos rfl, map_pow, map_natCast]
    · intro i _ hij
      rw [hs, if_neg hij, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hA : ‖β j * (p : CC) ^ m0 - ((s j).1 x' - x')‖ ≤ (p : ℝ) ^ 2 * e := by
    have h := hyp (s j)
    rw [hsj] at h
    exact h.trans hee
  have hB : ‖(s j).1 (x' - x'') - (x' - x'')‖ ≤ (p : ℝ) ^ 2 * e :=
    ultrametric_norm_sub_le_of_le₅ (by rw [isometricAutFixing_norm]; exact hx'') hx''
  have hD : ‖β j * (p : CC) ^ m0 - ((s j).1 x'' - x'')‖ ≤ (p : ℝ) ^ 2 * e := by
    have : β j * (p : CC) ^ m0 - ((s j).1 x'' - x'') =
        (β j * (p : CC) ^ m0 - ((s j).1 x' - x')) + ((s j).1 (x' - x'') - (x' - x'')) := by
      rw [map_sub]; ring
    rw [this]
    exact ultrametric_norm_add_le_of_le₆ hA hB
  have hu : β j * (p : CC) ^ m0 ∈ S.FF :=
    S.FF.mul_mem (hβ j) (S.FF.pow_mem (natCast_mem S.FF p) m0)
  have hsubK : ∀ a ∈ rootsAdjoinClosure S r, ∀ b ∈ rootsAdjoinClosure S r, a - b ∈ rootsAdjoinClosure S r :=
    fun a ha b hb => rootsAdjoinClosure_sub ha hb
  have hsx : (s j).1 x'' ∈ rootsAdjoinClosure S r := galois_apply_mem_towerLimit S hK (s j) hx''m
  have hv : (s j).1 x'' - x'' ∈ rootsAdjoinClosure S r := rootsAdjoinClosure_sub hsx hx''m
  have hDm : β j * (p : CC) ^ m0 - ((s j).1 x'' - x'') ∈ rootsAdjoinClosure S r :=
    rootsAdjoinClosure_sub (mem_rootsAdjoinClosure_of_mem_FF hu) hv
  have hRD : R (β j * (p : CC) ^ m0 - ((s j).1 x'' - x'')) = β j * (p : CC) ^ m0 := by
    rw [hasComponentMap_sub hsubK hRadd (mem_rootsAdjoinClosure_of_mem_FF hu) hv, hasComponentMap_sub hsubK hRadd hsx hx''m,
      hRs j x'' hx''m, hRF _ hu, sub_self, sub_zero]
  have key := (hRde _ hDm).trans hD
  rw [hRD, norm_mul, norm_mul, norm_pow, S.norm_p] at key
  have hde : 0 < ‖S.de‖ := norm_pos_iff.2 (gaussFieldSetting_de_ne_zero S)
  have hrhs : (p : ℝ) ^ ((m0 : ℝ) + 2 - Real.logb p ‖S.de‖ - k) =
      (p : ℝ) ^ m0 * ((p : ℝ) ^ 2 * e) / ‖S.de‖ := by
    rw [he_def, show (m0 : ℝ) + 2 - Real.logb p ‖S.de‖ - k =
        ((m0 : ℝ) + 2 + (-(k : ℝ))) - Real.logb p ‖S.de‖ by ring,
      Real.rpow_sub hp0, Real.rpow_add hp0, Real.rpow_add hp0, Real.rpow_natCast,
      Real.rpow_logb hp0 hp1' hde, Real.rpow_two]
    ring
  rw [hrhs, le_div_iff₀ hde]
  have hpm : (p : ℝ) ^ m0 * ((p : ℝ)⁻¹) ^ m0 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
  calc ‖β j‖ * ‖S.de‖ = (p : ℝ) ^ m0 * (‖S.de‖ * (‖β j‖ * ((p : ℝ)⁻¹) ^ m0)) := by
        linear_combination (‖β j‖ * ‖S.de‖) * hpm.symm
    _ ≤ (p : ℝ) ^ m0 * ((p : ℝ) ^ 2 * e) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg hp0.le _)

theorem hyodoKummerIndependenceOfInputs_thm : HyodoKummerIndependenceOfInputs.{u} := by
  intro p _ CC _ _ _ _ _ S m0 hR hAx
  exact HyB_at_of S m0 hR hAx

theorem HyB_unif_of_inputs_thm : HyodoKummerIndependenceUniformOfInputs.{u} := by
  intro p _ N r0 CC _ _ _ _ _ S hN hr0 hR hAx
  obtain ⟨m0, hm0, hRm⟩ := hR
  have h := HyB_at_of S m0 hRm hAx
  intro ε r κ hK β x' k hβ hyp j
  refine (h ε r κ hK β x' k hβ hyp j).trans ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  apply Real.rpow_le_rpow_of_exponent_le hp1
  have hmN : m0 ≤ N := by
    have := Nat.lt_pow_self (n := m0) (Fact.out : p.Prime).one_lt
    omega
  have : (m0 : ℝ) ≤ N := by exact_mod_cast hmN
  rw [hr0]
  linarith

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
