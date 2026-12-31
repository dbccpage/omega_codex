import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter GeneralLinearForms.Main.Top

theorem s_lift : St_lift := by
  refine ⟨fun M j hM hj => ?_, fun k _ _ M j S χ ⟨hM2, hEx⟩ hj ⟨he, ht⟩ => ?_⟩
  · obtain ⟨J, ⟨χ, m⟩, h, -⟩ := deepCharacters_dch_holds M j hM hj
    obtain ⟨ev, t, c, e⟩ := h χ m
    obtain ⟨a, b, ab⟩ := c.pow_right (n := j)
    have M0 : (0 : ℤ) < M ^ j := by positivity
    obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le (a := (|a| + 1) * M ^ j - a - 1) (by nlinarith [le_abs_self a, abs_nonneg a])
    refine ⟨χ ^ (u + 1), by rw [DirichletCharacter.Even, MulChar.pow_apply' _ u.succ_ne_zero, ev, one_pow], fun y => ?_⟩
    rw [MulChar.pow_apply' _ u.succ_ne_zero, e, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
    refine ⟨((|a| + 1) * t + b) * y, ?_⟩
    have ab := congrArg (Int.cast : ℤ → ℂ) ab
    have hu := congrArg (Int.cast : ℤ → ℂ) hu
    have : (M : ℂ) ^ j ≠ 0 := by exact_mod_cast M0.ne'
    generalize |a| = x at *
    push_cast at *
    field_simp
    linear_combination (-y) * ab - t * y * hu
  have hb := adelic_analysis_basis_statement k
  have hc := adelicAnalysis_aux_three_holds k 1
  have hMk : (M : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : M ^ (2 * j) ≠ 0 := pow_ne_zero _ (by omega)
  have hSm : ∀ v : Pl k, ((M ^ (2 * j) : ℕ) : 𝓞 k) ∈ v.asIdeal → v ∈ S := fun v h => by
    rw [Nat.cast_pow] at h; exact (hEx v).mpr (v.isPrime.mem_of_pow_mem _ h)
  obtain ⟨χ', hχ, hS, hpow⟩ := s_RankinSelbergIntegrals_St_chi k S _ (every_place_dirichlet_statement k _ χ S hm fun v hv h => hv (hSm v h))
  have hS' : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v) := hS
  have hr : χ' ^ (Nat.totient (M ^ (2 * j))) = 1 := hpow _ fun v hv => by
    obtain ⟨u, hu⟩ := unit_norm (M ^ (2 * j)) v (fun h => hv (hSm v h))
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
  obtain ⟨ε, M', hε, hM', hN⟩ := nb hc χ' hχ _ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)) hr
  obtain ⟨N, hN0, hN1⟩ := mkS hb S ((M : k) ^ j) (pow_ne_zero _ hMk)
  obtain ⟨a, ha0, ha1⟩ := mkS hb S (((-1 : ℤ) : k) / (M : k) ^ (2 * j)) (div_ne_zero (by simp) (pow_ne_zero _ hMk))
  refine ⟨N, a, χ', ⟨hχ, ⟨hN0, fun v => ?_, fun v hv => ?_⟩, ⟨ha0, fun v => ?_⟩, fun y hy => ?_⟩, hS', fun v hv => ⟨?_, ?_⟩, _, Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm), hr⟩
  · rw [hN1]; split_ifs
    · have := int_le hb ((M : 𝓞 k) ^ j) v
      simpa using this
    · rw [norm_one]
  · rw [hN1, if_neg (by simpa using hv), norm_one]
  · rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, ha1, hN1]
    split_ifs with hv
    · rw [← map_pow, ← map_mul]
      rw [← pow_mul, mul_comm j 2, div_mul_cancel₀ _ (pow_ne_zero _ hMk)]; simp
    · simp
  · exact val_main hb hc adelic_analysis_strong_approximation M j hM2 hj S hEx χ he (-1) (by simpa using ht) χ' hχ hS' ε M' hε hM' hN N a hN1 ha1 y hy
  · rw [hN1, if_pos hv]; simp
  · rw [ha1, if_pos hv, ← map_natCast (algebraMap k (v.adicCompletion k)), ← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hMk)]; simp

end GeneralLinearForms.EpsilonFactors₂
