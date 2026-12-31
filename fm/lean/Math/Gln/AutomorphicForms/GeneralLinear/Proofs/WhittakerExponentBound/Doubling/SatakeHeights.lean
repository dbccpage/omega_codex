import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.SatakeSystems.SatakeHeights
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingSatakeHeights
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_char → SatakeUniqueness.SatakeParametersUnique₂ → SatakeSystems.St_Hts → WhittakerExponentBound.UnitarySatakeOfExactProducts := by
  intro hq hchar hU hH k _ _ τ S' b hP hT hPar v hv z hz
  haveI : Infinite (Pl k) := (hq k).2.1
  have hS : ∀ᶠ w in cofinite, w ∉ S' := by
    have : {w | ¬ w ∉ S'} = (S' : Set (Pl k)) := by ext w; simp
    show {w | ¬ w ∉ S'}.Finite
    rw [this]; exact S'.finite_toSet
  obtain ⟨w, ⟨a, ha, h1⟩, hw⟩ := (hT.and hS).exists
  have hab : a = b w := hU k τ w a (b w) ha (hPar w hw)
  have hH' := hH k S' hP τ b hPar v hv w hw
  have hmem : ht v z ∈ (b v).map (ht v) := Multiset.mem_map_of_mem _ hz
  rw [hH'] at hmem
  obtain ⟨y, hy, hyz⟩ := Multiset.mem_map.1 hmem
  have hy1 : ‖y‖ = 1 := h1 y (hab ▸ hy)
  have h0 : ht v z = 0 := by rw [← hyz]; unfold ht; rw [hy1, Real.log_one, zero_div]
  obtain ⟨η, _, _, hη⟩ := (hchar k).1 τ
  have hpr := (hη v (b v) (hPar v hv)).2
  have hz0 : z ≠ 0 := by
    intro h
    have : (b v).prod = 0 := Multiset.prod_eq_zero (h ▸ hz)
    rw [this, norm_zero] at hpr; exact zero_ne_one hpr
  have hq2 := (hq k).1 v
  unfold ht at h0
  have hl : Real.log ‖z‖ = 0 := by
    rcases div_eq_zero_iff.1 h0 with h | h
    · exact h
    · exact absurd h (Real.log_pos (by linarith)).ne'
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 hz0) hl

end GeneralLinearForms.Proofs₂.DoublingSatakeHeights
