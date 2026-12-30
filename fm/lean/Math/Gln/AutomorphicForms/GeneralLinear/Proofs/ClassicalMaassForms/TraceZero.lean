import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.SphericalSquareEstimates

open NumberField Complex RamanujanSelberg Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassTraceZero
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

def sc (n : ℕ) (t : ℝ) (ht : t ≠ 0) : GL (Fin n) ℝ :=
  ⟨t • 1, t⁻¹ • 1, by simp [smul_smul, ht], by simp [smul_smul, ht]⟩

theorem main : ConverseTheoremPreliminaries.St_r1 → GodementJacquet.CasimirEigenvalueFormula → InfinitesimalCharacterSumZero := by
  intro hr1 hcas n φ l hinf hφ hinv
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra h; push Not at h; exact hφ (funext h)
  obtain ⟨c, r, hc⟩ := hcas n
  have h1 := (hc φ l hinf x).1
  let z : ℝ → GL (Fin n) ℝ := fun u => if h : 0 < 1 + u then x * sc n (1 + u) h.ne' else x
  have hz0 : z 0 = x := by
    apply Units.ext
    simp [z, sc]
  have hconst : (fun u => φ (z u)) = fun _ => φ x := by
    funext u
    by_cases h : 0 < 1 + u
    · simp only [z, dif_pos h]; exact hinv x _ (1 + u) h rfl
    · simp only [z, dif_neg h]
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), (z u).val = (z 0).val + (u - 0) • x.val := by
    have : ∀ᶠ u in 𝓝 (0 : ℝ), (-1 : ℝ) < u := lt_mem_nhds (by norm_num)
    filter_upwards [this] with u hu
    have h : 0 < 1 + u := by linarith
    rw [hz0]
    simp only [z, dif_pos h, sc, Units.val_mul, sub_zero, add_smul, one_smul]
    rw [mul_add, mul_one, mul_smul_comm, mul_one]
  have hd := (hr1 n φ hinf.2.1).2.2.2.2 z x.val 0 hev
  rw [hconst, hz0] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (φ x))
  have hone : x.inv * x.val = 1 := x.inv_val
  rw [hone] at h0
  have : ∑ a, wd [(a, a)] φ x = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun d _ hd => by simp [Matrix.one_apply, hd.symm]) (by simp)]
    simp
  rw [this] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_right hx

end GeneralLinearForms.Proofs₂.MaassTraceZero
