import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Approximation.LocalIntegers

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicStrongApproximation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {k : Type} [Field k] [NumberField k]

theorem val_N (v : Pl k) (N : ℕ) :
    Valued.v ((N : v.adicCompletion k)) = v.intValuation (N : 𝓞 k) := by
  have h : ((N : v.adicCompletion k)) = algebraMap k _ (((N : 𝓞 k)) : k) := by simp
  rw [h, val_int]

theorem val_N_ne (v : Pl k) (N : ℕ) (hN : N ≠ 0) : Valued.v ((N : v.adicCompletion k)) ≠ 0 := by
  rw [val_N]; exact v.intValuation_ne_zero _ (Nat.cast_ne_zero.mpr hN)

theorem chinese_remainder_integral_adele (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (b : Ad k) (hb' : IsIntegralAdele₂ b) (N : ℕ) (hN : N ≠ 0) :
    ∃ η : 𝓞 k, ∀ v : Pl k, Valued.v (pv v b + algebraMap k _ (η : k)) ≤ Valued.v ((N : v.adicCompletion k)) := by
  have hbv : ∀ v : Pl k, Valued.v (pv v b) ≤ 1 := fun v => (norm_le_one_iff_valued_le_one₅ hb v _).mp (hb' v)
  have hNc : ∀ v : Pl k, (N : v.adicCompletion k) ≠ 0 := fun v h => val_N_ne v N hN (by rw [h, map_zero])
  choose e he using fun v : Pl k => exists_exp _ (val_N_ne v N hN)
  choose r hr using fun v : Pl k => approxE hb v (-(pv v b)) (by rw [Valuation.map_neg]; exact hbv v)
    (N : v.adicCompletion k) (hNc v) (val_nat_le v N) (e v)
  set S := (HeightOneSpectrum.Support.finite (𝓞 k) (((N : 𝓞 k) : k))⁻¹).toFinset with hS
  obtain ⟨η, hη⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun v : Pl k => v.asIdeal) e (fun v _ => v.prime)
    (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) (fun v => r v.1)
  refine ⟨η, fun v => ?_⟩
  by_cases hv : v ∈ S
  · have h1 : Valued.v (algebraMap k (v.adicCompletion k) ((η - r v : 𝓞 k) : k)) ≤ WithZero.exp (-(e v : ℤ)) := by
      rw [val_int]; exact (v.intValuation_le_pow_iff_mem _ _).mpr (hη v hv)
    calc Valued.v (pv v b + algebraMap k (v.adicCompletion k) (η : k))
        = Valued.v (-(-(pv v b) - algebraMap k (v.adicCompletion k) (r v : k)) +
            algebraMap k (v.adicCompletion k) ((η - r v : 𝓞 k) : k)) := by
          congr 1
          rw [show ((η - r v : 𝓞 k) : k) = (η : k) - (r v : k) by push_cast; ring, map_sub]; ring
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le (by rw [Valuation.map_neg]; exact (hr v).trans (max_le le_rfl (he v))) (h1.trans (he v))
  · have hv' : ¬ 1 < v.valuation k (((N : 𝓞 k) : k))⁻¹ := by
      intro h; apply hv; rw [hS, Set.Finite.mem_toFinset]; exact h
    push Not at hv'
    have hpos : 0 < v.valuation k ((N : 𝓞 k) : k) := by
      rw [← val_coe, val_int]; exact zero_lt_iff.mpr (v.intValuation_ne_zero _ (Nat.cast_ne_zero.mpr hN))
    rw [map_inv₀, inv_le_one₀ hpos] at hv'
    have h1 : 1 ≤ Valued.v ((N : v.adicCompletion k)) := by
      have h : ((N : v.adicCompletion k)) = algebraMap k _ (((N : 𝓞 k)) : k) := by simp
      rw [h, val_coe]; exact hv'
    refine le_trans ?_ h1
    refine (Valuation.map_add _ _ _).trans (max_le (hbv v) ?_)
    rw [val_int]; exact v.intValuation_le_one _

theorem exists_rational_add_integralAdele (hb : GeneralLinearForms.AdelicAnalysis.AdeleComponentProperties k) (a : Ad k) : ∃ ξ : k, IsIntegralAdele₂ (algebraMap k (Ad k) ξ + a) := by
  obtain ⟨N, hN, hNa⟩ := hb.den a
  obtain ⟨η, hη⟩ := chinese_remainder_integral_adele hb ((N : Ad k) * a) hNa N hN
  refine ⟨(η : k) / N, fun v => ?_⟩
  rw [norm_le_one_iff_valued_le_one₅ hb]
  have hN0 : (N : v.adicCompletion k) ≠ 0 := fun h => val_N_ne v N hN (by rw [h, map_zero])
  have hpos : 0 < Valued.v ((N : v.adicCompletion k)) := zero_lt_iff.mpr (val_N_ne v N hN)
  have hpv : pv v (algebraMap k (Ad k) ((η : k) / N) + a) * (N : v.adicCompletion k) =
      pv v ((N : Ad k) * a) + algebraMap k (v.adicCompletion k) (η : k) := by
    rw [map_add, map_mul, map_natCast, (hb.alg _).2.1 v, map_div₀, map_natCast]
    field_simp
    ring
  have hle : Valued.v (pv v (algebraMap k (Ad k) ((η : k) / N) + a)) * Valued.v ((N : v.adicCompletion k))
      ≤ 1 * Valued.v ((N : v.adicCompletion k)) := by
    rw [← map_mul, hpv, one_mul]; exact hη v
  exact le_of_mul_le_mul_right hle hpos

end GeneralLinearForms.Proofs₂.AdelicStrongApproximation
