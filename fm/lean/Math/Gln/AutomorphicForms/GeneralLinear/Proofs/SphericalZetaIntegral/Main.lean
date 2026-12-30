import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.SphericalZetaIntegral.IntegralMatrixIndicator
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Nonzero

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalZetaEulerFactors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.SphericalZetaIntegral

theorem main : NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.ClassNonemptyWithParameters → WhittakerRays.St_o0 → WhittakerRays.St_o2 → WhittakerRays.St_o4 → SphericalGodementJacquetIntegral → UnramifiedEigenformOrderedSatake := by
  intro q1 lcF clneS o0 o2 o4 ztS k _ _ _ _ v e β hE hS
  obtain ⟨pr, ⟨μ, hμ⟩, _⟩ := lcF k v
  have hfin : {u : Pl k | ¬ ∃ a, Sat u e.φ a}.Finite := hE
  obtain ⟨φ, M, hCl, _, _, _, hSat⟩ := clneS k e hfin.toFinset
    (Function.update (fun u => if h : ∃ a, Sat u e.φ a then h.choose else 0) v β) (fun u hu => by
      by_cases huv : u = v
      · subst huv; rw [Function.update_self]; exact hS
      · have h : ∃ a, Sat u e.φ a := by
          by_contra h; exact hu (hfin.mem_toFinset.2 h)
        rw [Function.update_of_ne huv, dif_pos h]; exact h.choose_spec)
  have hSv : Sat v φ β := by
    have := hSat v (fun h => (hfin.mem_toFinset.1 h) ⟨β, hS⟩)
    rwa [Function.update_self] at this
  have hc : IsCuspForm φ := hCl.1
  have h0 : (0 : ℂ) ∉ β := GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.sat_ne hc.ne hSv
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters.unif_ex v
  obtain ⟨o, ho⟩ := o0 k v e hE
  obtain ⟨α, p, _, _, hlen, hex, hcount⟩ := o4 k v e o ho hE
  obtain ⟨N, Er, fr, σ1, hd, hEnt⟩ := o2 k v μ e o ho (α : Multiset ℂ) (fun z hz => by
    rw [hcount z hz, Multiset.coe_count]; omega) φ hCl _ (integral_matrix_indicator_mem_TsF e.n)
  obtain ⟨C, hC⟩ := hc.bdd
  obtain ⟨vol, σ2, hvol, hz⟩ := ztS k e.n v ϖ μ 0 φ β e.pos hϖ ⟨hc.cont, C, by simpa using hC⟩ hSv h0
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hc.ne
  have hle : β ≤ (α : Multiset ℂ) := core (q := q v) (by have := (q1 k).1 v; linarith) β α (fun s => ∑ r, Er r s * fr r g) (vol * φ g) (max σ1 σ2) h0
    (Differentiable.fun_sum fun r _ => (hd r).mul_const _) (mul_ne_zero (by exact_mod_cast hvol.ne') hg) (fun s hs => by
      have h1 := hEnt s ((le_max_left _ _).trans_lt hs) g
      have h2 := hz s ((le_max_right _ _).trans_lt hs) g
      unfold qs at h1 h2
      show _ * (∑ r, Er r s * fr r g) = _
      rw [← h1, ← h2]; ring)
  have heq : β = (α : Multiset ℂ) := Multiset.eq_of_le_of_card_le hle (by rw [Multiset.coe_card, hSv.1]; exact hlen)
  refine ⟨α, hex ?_, heq.symm⟩
  rw [← hSv.1, heq, Multiset.coe_card]

end GeneralLinearForms.Proofs₂.SphericalZetaEulerFactors
