import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.FixedPointFormula

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

open PowerSeries AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.G.ChebotarevRationality

theorem chebotarev_rationality_holds : FixedPointPowerSumFormula := by
  intro Y τ Q g h hQ hfix hcls
  have hc1 : ∀ n : ℕ, 2 * g ≤ n + 1 →
      ((Eff τ n).ncard : ℤ) * ((Q : ℤ) - 1) = (h 1 : ℤ) * ((Q : ℤ) ^ (n + 1 - g) - 1) := fun n hn => by
    simpa using (hcls 1 le_rfl).2 n hn
  obtain ⟨s, hs, e1, hpow⟩ := exists_fixed_point_power_sum_formula τ Q g (h 1) hQ hfix hc1
  have hfix2 : ∀ m : ℕ, 1 ≤ m → {x : Y | ((τ ^ 2) ^ m) x = x}.Finite := fun m hm => by
    rw [← pow_mul]; exact hfix _ (by omega)
  have hc2 : ∀ n : ℕ, 2 * g ≤ n + 1 → ((Eff (τ ^ 2) n).ncard : ℤ) * (((Q ^ 2 : ℕ) : ℤ) - 1) =
      (h 2 : ℤ) * (((Q ^ 2 : ℕ) : ℤ) ^ (n + 1 - g) - 1) := fun n hn => by
    have := (hcls 2 (by norm_num)).2 n hn
    push_cast
    exact this
  obtain ⟨t, ht, e2, hpow2⟩ := exists_fixed_point_power_sum_formula (τ ^ 2) (Q ^ 2) g (h 2) (by nlinarith) hfix2 hc2
  refine ⟨s, fun b hb => ⟨fun hbQ => ?_, fun hbQ => ?_⟩, hpow⟩
  · exact not_mem_inverse_roots Q g (h 1) hQ (hcls 1 le_rfl).1 (fun n => (Eff τ n).ncard) hc1 s hs e1 (hbQ ▸ hb)
  · have hmem : ((Q ^ 2 : ℕ) : ℂ) ∈ s.map (fun b => b ^ 2) :=
      Multiset.mem_map.2 ⟨b, hb, by rw [hbQ]; push_cast; ring⟩
    have hS : (seriesWithoutConstantTerm fun m => -(t.map fun b => b ^ m).sum) =
        seriesWithoutConstantTerm fun m => -((s.map fun b => b ^ 2).map fun b => b ^ m).sum := by
      ext m
      simp only [seriesWithoutConstantTerm, coeff_mk]
      split_ifs with hm0
      · rfl
      · have a1 := hpow2 m (by omega)
        have a2 := hpow (2 * m) (by omega)
        rw [← pow_mul] at a1
        push_cast at a1
        rw [← pow_mul] at a1
        have hsum : (s.map fun b => (b ^ 2) ^ m).sum = (s.map fun b => b ^ (2 * m)).sum := by
          simp_rw [← pow_mul]
        rw [Multiset.map_map]
        simp only [Function.comp_def]
        linear_combination a2 - a1 + hsum
    have hprod : (t.map fun b => 1 - C b * X).prod = ((s.map fun b => b ^ 2).map fun b => 1 - C b * X).prod := by
      have h1 := isLogDerivativeSeries_prod t
      rw [hS] at h1
      exact isLogDerivativeSeries_unique_left h1 (isLogDerivativeSeries_prod _)
    exact not_mem_inverse_roots (Q ^ 2) g (h 2) (by nlinarith) (hcls 2 (by norm_num)).1
      (fun n => (Eff (τ ^ 2) n).ncard) hc2 (s.map fun b => b ^ 2) (by rw [Multiset.card_map]; exact hs)
      (e2.trans hprod) hmem

end FunctionFieldChebotarev
end G
end PadicSections
