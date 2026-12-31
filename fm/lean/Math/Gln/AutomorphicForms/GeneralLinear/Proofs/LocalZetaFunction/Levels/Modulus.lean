import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelModulus
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → St_mod := by
  intro hbas k _ _ S M₁ M₂
  have B := hbas k
  have one : ∀ M : (Ad k)ˣ, ∀ᶠ u in cofinite, ‖pv u M.val‖ = 1 := fun M => by
    filter_upwards [B.ae M.val, B.ae M⁻¹.val] with u h1 h2
    have h3 : ‖pv u M.val‖ * ‖pv u M⁻¹.val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    have p1 := norm_nonneg (pv u M.val)
    nlinarith
  have ne0 : ∀ (M : (Ad k)ˣ) u, 0 < ‖pv u M.val‖ := fun M u => by
    have h3 : ‖pv u M.val‖ * ‖pv u M⁻¹.val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h, zero_mul] at h3; exact zero_ne_one h3
  have hfin : {u | ¬ (‖pv u M₁.val‖ = 1 ∧ ‖pv u M₂.val‖ = 1)}.Finite := Filter.eventually_cofinite.1 ((one M₁).and (one M₂))
  have hc : ∀ u : Pl k, ∃ c : u.adicCompletion k, c ≠ 0 ∧ ‖c‖ < 1 ∧ ‖c‖ ≤ ‖pv u M₁.val‖ ∧ ‖c‖ ≤ ‖pv u M₂.val‖ := fun u => by
    obtain ⟨ϖ, hϖ⟩ := exUnif u
    have hlt : ‖ϖ.val‖ < 1 := by
      by_contra h
      push_neg at h
      have := (((B.nrm u (1 : u.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
      rw [map_one, hϖ] at this
      exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
    have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min (ne0 M₁ u) (ne0 M₂ u)) hlt
    have hle : ‖ϖ.val‖ ^ (N + 1) ≤ ‖ϖ.val‖ ^ N := pow_le_pow_of_le_one hp.le hlt.le (Nat.le_succ N)
    refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, ?_, ?_, ?_⟩
    · rw [norm_pow]; exact pow_lt_one₀ hp.le hlt (Nat.succ_ne_zero N)
    · rw [norm_pow]; exact le_trans hle (le_trans hN.le (min_le_left _ _))
    · rw [norm_pow]; exact le_trans hle (le_trans hN.le (min_le_right _ _))
  choose c c0 c1 c2 c3 using hc
  set S' : Finset (Pl k) := S ∪ hfin.toFinset with hS'
  have off : ∀ u, u ∉ S' → ‖pv u M₁.val‖ = 1 ∧ ‖pv u M₂.val‖ = 1 := fun u hu => by
    by_contra h
    exact hu (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))
  have ev1 : ∀ f : ∀ u : Pl k, u.adicCompletion k, ∀ᶠ u in cofinite, ‖(if u ∈ S' then f u else 1 : u.adicCompletion k)‖ ≤ 1 := fun f => by
    refine Filter.eventually_cofinite.2 (S'.finite_toSet.subset fun u hu => ?_)
    by_contra hne
    apply hu
    have hne' : u ∉ S' := fun h => hne (Finset.mem_coe.2 h)
    rw [if_neg hne', norm_one]
  obtain ⟨x, hx1, hx2⟩ := B.ex 1 _ (ev1 c)
  obtain ⟨y, hy1, hy2⟩ := B.ex 1 _ (ev1 fun u => (c u)⁻¹)
  have hxy : x * y = 1 := by
    refine B.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun u => ?_
    rw [map_mul, hx2, hy2, map_one]
    by_cases h : u ∈ S'
    · rw [if_pos h, if_pos h, mul_inv_cancel₀ (c0 u)]
    · rw [if_neg h, if_neg h, mul_one]
  refine ⟨S', ⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, Finset.subset_union_left, ⟨hx1, fun u => ?_, fun u hu => ?_⟩, fun u => ?_, fun u hu => ?_⟩
  · show ‖pv u x‖ ≤ 1
    rw [hx2]; split_ifs
    · exact (c1 u).le
    · rw [norm_one]
  · show ‖pv u x‖ = 1
    rw [hx2, if_neg (by simpa using hu), norm_one]
  · show ‖pv u x‖ ≤ _ ∧ ‖pv u x‖ ≤ _
    rw [hx2]
    by_cases h : u ∈ S'
    · rw [if_pos h]; exact ⟨c2 u, c3 u⟩
    · rw [if_neg h, norm_one, (off u h).1, (off u h).2]; exact ⟨le_refl _, le_refl _⟩
  · show ‖pv u x‖ < 1
    rw [hx2, if_pos (Finset.mem_union_left _ hu)]; exact c1 u

end GeneralLinearForms.Proofs₂.LevelModulus
