import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.HaarMeasure.HaarCharacterBound

open NumberField Filter MeasureTheory Matrix
open scoped ENNReal NNReal Topology
open RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

theorem main : GeneralLinearForms.AdelicAnalysis.St_box → GeneralLinearForms.AdelicAnalysis.AllIdeleLogNormProperties → GeneralLinearForms.AdelicAnalysis.St_scal → GeneralLinearForms.AdelicAnalysis.St_avg → GeneralLinearForms.ReductionTheory.St_mat →
    GeneralLinearForms.ReductionTheory.ReductionTheoryDef3 → GeneralLinearForms.ReductionTheory.St_iw → GeneralLinearForms.ReductionTheory.St_lin := by
  intro _ hL hS hA hM hO hI k _ _ _ n g
  have hadd : ∀ g h : G k n, (fun g => Real.log (chi g) - lnd g) (g * h) =
      (fun g => Real.log (chi g) - lnd g) g + (fun g => Real.log (chi g) - lnd g) h := by
    intro g h
    simp only
    rw [chi_mul, NNReal.coe_mul, Real.log_mul (NNReal.coe_pos.mpr (chi_pos g)).ne'
      (NNReal.coe_pos.mpr (chi_pos h)).ne', (hO k n).lnd.2.1 g h]
    ring
  have hbd : ∀ C, ∃ B, ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), |(fun g => Real.log (chi g) - lnd g) o| ≤ B := by
    intro C
    obtain ⟨B, hB⟩ := chi_le (k := k) (n := n) hO hA C
    obtain ⟨D, hD⟩ := ((hO k n).cpt C).exists_bound_of_continuousOn (hO k n).lnd.1.continuousOn
    refine ⟨B + D, fun o ho => ?_⟩
    have hp : 0 < (chi o : ℝ) := chi_pos o
    have hu : Real.log (chi o) ≤ B := (Real.log_le_sub_one_of_pos hp).trans (by linarith [hB o ho])
    have hinv : o⁻¹ ∈ (BoundedEntriesSet₂ C : Set (G k n)) := ((hO k n).mul C C o ho).1
    have hl : -B ≤ Real.log (chi o) := by
      have h5 : Real.log (chi o⁻¹) ≤ B :=
        (Real.log_le_sub_one_of_pos (NNReal.coe_pos.mpr (chi_pos o⁻¹))).trans (by linarith [hB _ hinv])
      rw [chi_inv, NNReal.coe_inv, Real.log_inv] at h5
      linarith
    have hd := hD o ho
    rw [Real.norm_eq_abs, abs_le] at hd
    simp only
    rw [abs_le]
    constructor <;> linarith [hd.1, hd.2]
  have hdg : ∀ t, (fun g => Real.log (chi g) - lnd g) (dg t : G k n) = 0 := by
    intro t
    simp only
    rw [haarCharacter_diagonal (hL k) hS hA hM t, Real.log_exp]
    ring
  have h0 := (hI k n).2 _ hadd hbd hdg
  have hg : (chi g : ℝ) = Real.exp (lnd g) := by
    have h6 := congrFun h0 g
    simp only [Pi.zero_apply] at h6
    rw [← Real.exp_log (NNReal.coe_pos.mpr (chi_pos g))]
    congr 1
    linarith
  have := (hA k (Fin n)).haar
  rw [show (· ᵥ* g.val) = ⇑(phi g) from rfl, map_phi, ENNReal.smul_def]
  congr 1
  rw [Real.exp_neg, ← hg, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]

end GeneralLinearForms.Proofs₂.AdelicRowHaarMeasure
