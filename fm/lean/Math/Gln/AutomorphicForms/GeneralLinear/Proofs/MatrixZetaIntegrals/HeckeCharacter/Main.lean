import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.AdditiveCharacterValue

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.St_psi → Rq.St_dir → RankinSelbergIntegrals.St_chi → St_T := by
  intro _ _ hbas hcmp hsa _ hdir hchi k _ _ M j S χ hEx hj hD
  obtain ⟨hM2, hEx⟩ := hEx
  obtain ⟨he, t, htM, ht⟩ := hD
  have hb := hbas k
  have hc := hcmp k 1
  have hMk : (M : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : M ^ (2 * j) ≠ 0 := pow_ne_zero _ (by omega)
  have hSm : ∀ v : Pl k, ((M ^ (2 * j) : ℕ) : 𝓞 k) ∈ v.asIdeal → v ∈ S := fun v h => by
    rw [Nat.cast_pow] at h; exact (hEx v).mpr (v.isPrime.mem_of_pow_mem _ h)
  obtain ⟨χ', hχ, hS, hpow⟩ := hchi k S _ (hdir k _ χ S hm fun v hv h => hv (hSm v h))
  have hS' : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v) := hS
  have hr : χ' ^ (Nat.totient (M ^ (2 * j))) = 1 := hpow _ fun v hv => by
    obtain ⟨u, hu⟩ := unit_norm (M ^ (2 * j)) v (fun h => hv (hSm v h))
    rw [← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
  obtain ⟨ε, M', hε, hM', hN⟩ := nb hc χ' hχ _ (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)) hr
  have ht0 : (t : k) ≠ 0 := by
    rw [Int.cast_ne_zero]
    rintro rfl
    rw [isCoprime_zero_left, Int.isUnit_iff] at htM
    omega
  obtain ⟨N, hN0, hN1⟩ := mkS hb S ((M : k) ^ j) (pow_ne_zero _ hMk)
  obtain ⟨a, ha0, ha1⟩ := mkS hb S ((t : k) / (M : k) ^ (2 * j)) (div_ne_zero ht0 (pow_ne_zero _ hMk))
  have htv : ∀ v ∈ S, (t : 𝓞 k) ∉ v.asIdeal := fun v hv h => by
    obtain ⟨u, u', huu⟩ := htM
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : 𝓞 k) = (u : 𝓞 k) * (t : 𝓞 k) + (u' : 𝓞 k) * (M : 𝓞 k) := by
      have := congrArg (Int.cast : ℤ → 𝓞 k) huu
      push_cast at this
      exact this.symm
    rw [this]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ h) (v.asIdeal.mul_mem_left _ ((hEx v).mp hv))
  refine ⟨N, a, χ', ⟨hχ, ⟨hN0, fun v => ?_, fun v hv => ?_⟩, ⟨ha0, fun v => ?_⟩, fun y hy => ?_⟩, hS', fun v hv => ?_⟩
  · rw [hN1]; split_ifs
    · have := int_le hb ((M : 𝓞 k) ^ j) v
      simpa using this
    · rw [norm_one]
  · rw [hN1, if_neg (by simpa using hv), norm_one]
  · rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, ha1, hN1]
    split_ifs with hv
    · rw [← map_pow, ← map_mul]
      have e2 : (t : k) / (M : k) ^ (2 * j) * ((M : k) ^ j) ^ 2 = t := by
        rw [← pow_mul, mul_comm j 2]; field_simp
      rw [e2]
      have := int_one hb v (t : 𝓞 k) (htv v hv)
      simpa using this
    · simp
  · exact val_main hb hc hsa M j hM2 hj S hEx χ he t ht χ' hχ hS' ε M' hε hM' hN N a hN1 ha1 y hy
  · rw [hN1, if_pos hv]; simp

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
