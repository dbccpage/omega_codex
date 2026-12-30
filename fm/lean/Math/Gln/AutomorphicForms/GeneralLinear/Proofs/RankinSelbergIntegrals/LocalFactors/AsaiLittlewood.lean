import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.LocalFactors.PairCauchy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiLittlewoodLocalFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.PairCauchyLocalFactor

theorem main : SymmetricFunctions.St_little → AsaiLocalPieriSeries := by
  intro hC n a s X L hn hs hs0 hsum
  rw [← cs_inj.hasSum_iff] at hsum
  · have := hC n a s X L hs ?_
    · rw [this, hs0]
    · convert hsum using 1
      funext μ
      have hl : 0 ≤ lastEntry (cs μ) := by rw [last_eq_apply_pred₂ hn]; simp [cs]
      have hN : ∑ j, cs μ j = ((∑ j, μ j : ℕ) : ℤ) := by simp [cs]
      simp only [Function.comp]
      rw [if_pos hl, hN, pad_self, zpow_natCast]
  · intro l hl
    obtain ⟨i, hi⟩ : ∃ i, l i < 0 := by
      by_contra hc
      push Not at hc
      exact hl ⟨fun i => (l i).toNat, funext fun i => Int.toNat_of_nonneg (hc i)⟩
    by_cases ha : Antitone l
    · have hlast : l ⟨n - 1, by omega⟩ < 0 := lt_of_le_of_lt (ha (show i ≤ ⟨n - 1, by omega⟩ from by
        show i.val ≤ n - 1
        have := i.2
        omega)) hi
      rw [if_neg, zero_mul]
      rw [last_eq_apply_pred₂ hn]
      omega
    · simp [hs.zero l ha]

end GeneralLinearForms.Proofs₂.AsaiLittlewoodLocalFactor
