import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Proofs₂.ConverseGluing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse

theorem exUnif {k : Type} [Field k] [NumberField k] (v : Pl k) : ∃ ϖ : (v.adicCompletion k)ˣ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have h1 : Valued.v ((π : k) : v.adicCompletion k) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact hπ
  have h0 : ((π : k) : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact WithZero.exp_ne_zero.symm h1
  exact ⟨Units.mk0 _ h0, h1⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → GluingEqualContentInvariance → St_co → ContentFunctionRules → ContentDifferenceUnipotentInvariance → St_D0 → St_ind → ConverseGluingTheorem := by
  intro _ _ hwap hgl1 hco hph hDs hD0 hind k _ _ m T M A B hm hT hM hG hc hTw hH γ y hγ
  have h1 : 1 ≤ m := by omega
  have g1 : G1 T M A := hgl1 k m T M A B hm hT hM hG
  have fx := hG.fxA
  have step : ∀ u ∉ T, ∀ c c' y, IsIdealMulPrime u c c' → TranslateValueAtContent T M A c' y = TranslateValueAtContent T M A c y := by
    intro u hu c c' y hN
    obtain ⟨ϖ, hϖ⟩ := exUnif u
    obtain ⟨l, hl⟩ := hH u hu
    have hs := fun y x t => hDs k m T M A u ϖ l hm hT hM fx g1 hu hϖ (hl ϖ hϖ) c c' y hN x t
    have h0 := hD0 k m T M A u c c' hm hT hM hc fx g1 hTw hu hs y
    exact sub_eq_zero.1 h0
  have free := hind k m T M A h1 hT hM fx g1 step
  obtain ⟨z, hz⟩ := hco k (m + 1) T y (Nat.succ_pos m)
  obtain ⟨z', hz'⟩ := hco k (m + 1) T (rat γ * y) (Nat.succ_pos m)
  have e1 := ((hph k m T M A h1 hT hM fx g1 z' y).1 γ hγ).1 hz'
  have one : Cong T (M ^ 2) (rat (1 : GL (Fin (m + 1)) k)) := by
    rw [map_one]; exact (hwap k (m + 1) T (M ^ 2)).2.1
  have e2 := ((hph k m T M A h1 hT hM fx g1 z y).1 1 one).1 (by rw [map_one, one_mul]; exact hz)
  rw [map_one, one_mul] at e2
  rw [← e1, ← e2]
  exact free z z' y

end GeneralLinearForms.Proofs₂.ConverseGluing
