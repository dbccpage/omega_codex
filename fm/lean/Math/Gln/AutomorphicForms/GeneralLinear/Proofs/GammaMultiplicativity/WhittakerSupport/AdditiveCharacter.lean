import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.LevelsIsobaricSums

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.AdditiveCharacter

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdditiveCharacterTrivialNearZero := by
  intro hbas hpsi hdif k _ _ v c
  have B := hbas k
  have hmul : ∀ (a : Ad k) (x : v.adicCompletion k), a * ev v x = ev v (pv v a * x) := by
    intro a x
    apply B.ext
    · rw [map_mul, (B.ev v x).1, (B.ev v _).1, mul_zero]
    · intro u
      by_cases hu : u = v
      · subst hu; rw [map_mul, (B.ev u x).2.1, (B.ev u _).2.1]
      · rw [map_mul, (B.ev v x).2.2 u hu, (B.ev v _).2.2 u hu, mul_zero]
  by_cases hc : c = 0
  · refine ⟨1, one_ne_zero, by simp, fun x _ => ?_⟩
    rw [hc, map_zero, zero_mul]
    have := (hpsi k).2.2.2.1 0
    rwa [map_zero] at this
  · obtain ⟨D, hD⟩ := hdif k
    have hD1 : ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 → psi (D.val * ev v x) = 1 := by
      intro x hx
      have := (hD.2.2 v 1).mpr (by simp) x hx
      rwa [one_mul] at this
    have hDv : pv v D.val ≠ 0 := (D.isUnit.map (pv v)).ne_zero
    have hcv : pv v (algebraMap k (Ad k) c) ≠ 0 := by
      rw [(B.alg c).2.1 v]
      exact (map_ne_zero _).mpr hc
    obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : v.adicCompletion k, t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ ‖t‖ ≤ ‖pv v D.val / pv v (algebraMap k (Ad k) c)‖ := by
      by_cases h : ‖pv v D.val / pv v (algebraMap k (Ad k) c)‖ ≤ 1
      · exact ⟨_, div_ne_zero hDv hcv, h, le_rfl⟩
      · exact ⟨1, one_ne_zero, by simp, by simpa using (not_le.mp h).le⟩
    refine ⟨t, ht0, ht1, fun x hx => ?_⟩
    have e : algebraMap k (Ad k) c * ev v x = D.val * ev v (pv v (algebraMap k (Ad k) c) * x / pv v D.val) := by
      rw [hmul, hmul]; congr 1; field_simp
    rw [e]
    apply hD1
    have h1 := le_trans hx ht2
    rw [norm_div] at h1
    rw [norm_div, norm_mul, div_le_one (norm_pos_iff.mpr hDv)]
    rw [le_div_iff₀ (norm_pos_iff.mpr hcv)] at h1
    linarith [mul_comm ‖x‖ ‖pv v (algebraMap k (Ad k) c)‖]

end GeneralLinearForms.Proofs₂.AdditiveCharacter
