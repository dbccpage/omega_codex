import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.MaassToAdelicForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvalueGeneratingSeries
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem ht_le (v : Pl ℚ) (p : ℕ) (hp : p.Prime) (hq : q v = p) (z : ℂ) (δ : ℝ) (h : ht v z ≤ δ) : ‖z‖ ≤ (p : ℝ) ^ δ := by
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact Real.rpow_nonneg (by linarith) _
  · have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    unfold ht at h
    rw [hq, div_le_iff₀ (Real.log_pos hP)] at h
    rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log h0]
    exact Real.exp_le_exp.2 (by linarith)

theorem main : RankinSelbergIntegrals.St_herm → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.CompleteHomogeneousGeneratingSeries → ClassicalHecke.HeckeSeriesCoefficientBound → ClassicalHecke.HeckeMultiplierMultiplicativeBound → ClassicalHecke.InverseSatakeHeckeBound := by
  intro hherm hq3a hq3 hhser hhb hmuP f N χ a b hN hSat hb
  have hv1 : ∀ (p : ℕ) (v : Pl ℚ), p.Prime → q v = p → ¬ p ∣ N → ‖(N : v.adicCompletion ℚ)‖ = 1 := by
    intro p v hp hv hpN
    have h := ((hq3 v p hp hv).2.2.1 (N : ℤ)).2.2 (fun h => hpN (Int.natCast_dvd_natCast.1 h))
    rwa [Int.cast_natCast] at h
  refine ⟨fun m δ hm hcop hδ => (hmuP N χ b).2.2 f.n m δ hm hcop (fun p hp hpN => ?_), fun p hp hpN => ?_⟩
  · obtain ⟨v, hv⟩ := hq3a.1 p hp
    have h1 := hv1 p v hp hv hpN
    rw [hb p v hp hv hpN]
    refine ⟨by rw [Multiset.card_map]; exact (hSat v h1).1, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have hw' : (conj w)⁻¹ ∈ a v := by
      have := Multiset.mem_map_of_mem (fun z => (conj z)⁻¹) hw
      rwa [hherm ℚ f v (a v) (hSat v h1)] at this
    have h2 := ht_le v p hp hv _ δ (hδ v h1 _ hw')
    rwa [norm_inv, RCLike.norm_conj, ← norm_inv] at h2
  · obtain ⟨v, hv⟩ := hq3a.1 p hp
    have h1 := hv1 p v hp hv hpN
    refine ⟨v, h1, hv, ?_⟩
    have e1 : (fun k : ℕ => muT χ b (p ^ k)) = fun k : ℕ => χ p ^ k * SphericalZetaIntegral.hZ (b p) k := funext fun k => (hmuP N χ b).2.1 p k hp
    have e2 : (a v).map (fun z => χ p * conj z) = (b p).map fun z => χ p * z := by
      rw [hb p v hp hv hpN, Multiset.map_map]
      conv_rhs => rw [← hherm ℚ f v (a v) (hSat v h1)]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun z _ => ?_
      simp
    rw [e1, e2]
    exact hhb.2.1 _ (b p) (χ p) (hhser (b p))

end GeneralLinearForms.Proofs₂.EigenvalueGeneratingSeries
