import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FactorOffPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepModulusFinitePlaces
open GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem small {k : Type} [Field k] [NumberField k] (B : AdelicAnalysis.AdeleComponentProperties k) (v : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ < ε ∧ ‖t‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := exUnif v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra h
    push_neg at h
    have := (((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1).1 (by rwa [norm_one])
    rw [map_one, hϖ] at this
    exact absurd this (not_le.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)))
  have hp : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨ϖ.val ^ (N + 1), pow_ne_zero _ ϖ.ne_zero, ?_, ?_⟩
  · rw [norm_pow]; exact lt_of_le_of_lt (pow_le_pow_of_le_one hp.le hlt.le (Nat.le_succ N)) hN
  · rw [norm_pow]; exact pow_lt_one₀ hp.le hlt (Nat.succ_ne_zero N)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → ExistsSmallModulus := by
  intro hbas _ _ k _ _ S' t ht
  have B := hbas k
  have h2 : ∀ u : Pl k, ∃ c : u.adicCompletion k, c ≠ 0 ∧ ‖c‖ ≤ ‖t u‖ ∧ ‖c‖ ≤ 1 := fun u => by
    obtain ⟨c, c0, c1, c2⟩ := small B u ‖t u‖ (norm_pos_iff.2 (ht u))
    exact ⟨c, c0, c1.le, c2.le⟩
  choose c c0 c1 c2 using h2
  have ev1 : ∀ f : ∀ u : Pl k, u.adicCompletion k, ∀ᶠ u in cofinite, ‖(if u ∈ S' then f u else 1 : u.adicCompletion k)‖ ≤ 1 := fun f => by
    refine Filter.eventually_cofinite.2 (S'.finite_toSet.subset fun u hu => ?_)
    by_contra hne
    apply hu
    have hne' : u ∉ S' := fun h => hne (Finset.mem_coe.2 h)
    rw [if_neg hne', norm_one]
  obtain ⟨x₁, hx1, hx2⟩ := B.ex 1 _ (ev1 c)
  obtain ⟨y₁, hy1, hy2⟩ := B.ex 1 _ (ev1 fun u => (c u)⁻¹)
  have hxy : x₁ * y₁ = 1 := by
    refine B.ext _ _ (by rw [map_mul, hx1, hy1, map_one, mul_one]) fun u => ?_
    rw [map_mul, hx2, hy2, map_one]
    by_cases h : u ∈ S'
    · rw [if_pos h, if_pos h, mul_inv_cancel₀ (c0 u)]
    · rw [if_neg h, if_neg h, mul_one]
  refine ⟨⟨x₁, y₁, hxy, by rw [mul_comm]; exact hxy⟩, ⟨hx1, fun u => ?_, fun u hu => ?_⟩, fun u hu => ?_⟩
  · show ‖pv u x₁‖ ≤ 1
    rw [hx2]; split_ifs
    · exact c2 u
    · rw [norm_one]
  · show ‖pv u x₁‖ = 1
    rw [hx2, if_neg (by simpa using hu), norm_one]
  · show ‖pv u x₁‖ ≤ _
    rw [hx2, if_pos hu]; exact c1 u

end GeneralLinearForms.Proofs₂.DeepModulusFinitePlaces
