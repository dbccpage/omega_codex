import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.FactoredVectorLemmas
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.UnitarityFirstPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : AdelicAnalysis.St_dif → GammaMultiplicativity.ExistsUnramifiedOutsideSuperset → AdelicAnalysis.St_bas → FactoredVectorUnramifiedParameters := by
  intro hdif hunS hbas k _ _ _ 𝕜 _ ι _ A n c v κ W hv
  refine ⟨⟨hv.cusp, hv.eig.mono fun u ⟨a, ha⟩ => ⟨a, ha, ha⟩, hv.lev⟩, ?_⟩
  have hfin : {u : Pl k | ¬ ∃ a, Sat u v a}.Finite := hv.eig
  obtain ⟨D₀, hD₀⟩ := hdif k
  have h1 : {u : Pl k | ¬ ‖pv u D₀.val‖ ≤ 1}.Finite := (hbas k).ae D₀.val
  have h2 : {u : Pl k | ¬ ‖pv u (D₀⁻¹).val‖ ≤ 1}.Finite := (hbas k).ae (D₀⁻¹).val
  obtain ⟨S, c₀, hS₀, hU, _⟩ := hunS k (hfin.toFinset ∪ h1.toFinset ∪ h2.toFinset)
  refine ⟨S, fun u => if e : ∃ a, Sat u v a then e.choose else 0, ⟨one_ne_zero, fun D hD u hu => ?_⟩, ?_, ?_⟩
  · have m1 : ‖pv u D₀.val‖ ≤ 1 := by
      by_contra hn
      exact hu (Finset.mem_coe.2 (hS₀ (Finset.mem_union_left _ (Finset.mem_union_right _ (h1.mem_toFinset.2 hn)))))
    have m2 : ‖pv u (D₀⁻¹).val‖ ≤ 1 := by
      by_contra hn
      exact hu (Finset.mem_coe.2 (hS₀ (Finset.mem_union_right _ (h2.mem_toFinset.2 hn))))
    have m3 : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
    have m4 : ‖pv u D₀.val‖ = 1 := by
      have p1 := norm_nonneg (pv u D₀.val)
      have p2 := norm_nonneg (pv u (D₀⁻¹).val)
      nlinarith
    rw [map_one, map_one, norm_one, ← hU.2 D hD u hu, hU.2 D₀ hD₀ u hu, m4]
  · intro u hu
    have e : ∃ a, Sat u v a := by
      by_contra hn
      exact hu (hS₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 hn))))
    simp only [dif_pos e]; exact e.choose_spec
  · refine ⟨⟨n, hv.pos, v, hv.cusp⟩, fun u hu => ?_⟩
    have e : ∃ a, Sat u v a := by
      by_contra hn
      exact hu (hS₀ (Finset.mem_union_left _ (Finset.mem_union_left _ (hfin.mem_toFinset.2 hn))))
    simp only [dif_pos e]; exact e.choose_spec

end GeneralLinearForms.Proofs₂.UnitarityFirstPart
