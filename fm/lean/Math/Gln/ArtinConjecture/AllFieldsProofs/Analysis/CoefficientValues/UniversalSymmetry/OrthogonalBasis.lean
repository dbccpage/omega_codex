import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.BestApproximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem orth {ι : Type} (T : Finset ι) (c : ι → ℂ_[p]) :
    ∃ (r : ℕ) (e : Fin r → ℂ_[p]) (a : ι → Fin r → ℂ_[p]), (∀ t i, a t i ∈ CritCl.NormalClosureCoefficientField K) ∧
      (∀ i, (p : ℝ)⁻¹ ≤ ‖e i‖ ∧ ‖e i‖ ≤ 1) ∧ (∀ t ∈ T, c t = ∑ i, a t i * e i) ∧
      ∀ d : Fin r → ℂ_[p], (∀ i, d i ∈ CritCl.NormalClosureCoefficientField K) → ∀ i, ‖d i‖ * ‖e i‖ ≤ ‖∑ j, d j * e j‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun _ => Fin.elim0, fun _ i => i.elim0, fun i => i.elim0, by simp, fun _ _ i => i.elim0⟩
  | insert t₀ S hnot ih =>
    obtain ⟨r, e, a, ha, he, hc, ho⟩ := ih
    obtain ⟨b, hb, hbest⟩ := orth_best (K := K) e (c t₀)
    by_cases hz : c t₀ - ∑ i, b i * e i = 0
    · refine ⟨r, e, Function.update a t₀ b, fun t i => ?_, he, fun t ht => ?_, ho⟩
      · rcases eq_or_ne t t₀ with rfl | h
        · simpa using hb i
        · simpa [Function.update_of_ne h] using ha t i
      · rcases eq_or_ne t t₀ with rfl | h
        · simpa using sub_eq_zero.1 hz
        · simpa [Function.update_of_ne h] using hc t ((Finset.mem_insert.1 ht).resolve_left h)
    · obtain ⟨q, hq, q0, hl, hu⟩ := orth_scale (K := K) hz
      refine ⟨r + 1, Fin.cons (q * (c t₀ - ∑ i, b i * e i)) e,
        Function.update (fun t => Fin.cons 0 (a t)) t₀ (Fin.cons q⁻¹ b), fun t i => ?_, fun i => ?_, fun t ht => ?_,
        fun d hd => ?_⟩
      · rcases eq_or_ne t t₀ with rfl | h
        · rw [Function.update_self]
          exact Fin.cases (by simpa using inv_mem hq) (fun j => by simpa using hb j) i
        · rw [Function.update_of_ne h]
          exact Fin.cases (by simp) (fun j => by simpa using ha t j) i
      · exact Fin.cases (by simpa using And.intro hl hu) (fun j => by simpa using he j) i
      · rcases eq_or_ne t t₀ with rfl | h
        · simp [Fin.sum_univ_succ, inv_mul_cancel_left₀ q0]
        · simpa [Fin.sum_univ_succ, Function.update_of_ne h] using hc t ((Finset.mem_insert.1 ht).resolve_left h)
      · set z := c t₀ - ∑ i, b i * e i with hzdef
        set v := ∑ j : Fin r, d j.succ * e j with hv
        have key : ‖d 0 * (q * z)‖ ≤ ‖d 0 * (q * z) + v‖ := by
          rcases eq_or_ne (d 0) 0 with h | h
          · simp [h]
          · have hs : d 0 * q ≠ 0 := mul_ne_zero h q0
            have hm := hbest (fun j => b j - d j.succ / (d 0 * q))
              fun j => sub_mem (hb j) (div_mem (hd _) (mul_mem (hd _) hq))
            have hsum : c t₀ - ∑ j, (b j - d j.succ / (d 0 * q)) * e j = z + v / (d 0 * q) := by
              rw [hzdef, hv, Finset.sum_div]
              simp only [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div]
              ring
            rw [hsum] at hm
            calc ‖d 0 * (q * z)‖ = ‖d 0 * q‖ * ‖z‖ := by rw [← norm_mul, mul_assoc]
              _ ≤ ‖d 0 * q‖ * ‖z + v / (d 0 * q)‖ := mul_le_mul_of_nonneg_left hm (norm_nonneg _)
              _ = ‖d 0 * (q * z) + v‖ := by rw [← norm_mul, mul_add, mul_div_cancel₀ _ hs, mul_assoc]
        intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← hv]
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [norm_mul] using key
        · simp only [Fin.cons_succ]
          calc ‖d j.succ‖ * ‖e j‖ ≤ ‖v‖ := ho (fun j => d j.succ) (fun j => hd _) j
            _ = ‖d 0 * (q * z) + v + -(d 0 * (q * z))‖ := by rw [add_neg_cancel_comm]
            _ ≤ max ‖d 0 * (q * z) + v‖ ‖-(d 0 * (q * z))‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ ‖d 0 * (q * z) + v‖ := max_le le_rfl (by rwa [norm_neg])

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
