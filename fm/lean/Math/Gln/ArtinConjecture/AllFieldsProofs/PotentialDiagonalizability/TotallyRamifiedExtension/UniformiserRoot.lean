import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniformizerRootAdjunction
open PadicHodge Polynomial
variable {p : ℕ} [Fact p.Prime]

def adjoinOverSubfield (U : PadicCoeffField p) (β : Qp p) : PadicCoeffField p := (IntermediateField.adjoin U {β}).restrictScalars ℚ_[p]

theorem le_adjoinOverSubfield (U : PadicCoeffField p) (β : Qp p) : U ≤ adjoinOverSubfield U β := fun x hx =>
  (IntermediateField.mem_restrictScalars _).2 ((IntermediateField.adjoin U {β}).algebraMap_mem ⟨x, hx⟩)

theorem self_mem_adjoinOverSubfield (U : PadicCoeffField p) (β : Qp p) : β ∈ adjoinOverSubfield U β :=
  (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin U {β} rfl)

theorem adjoinOverSubfield_le (U : PadicCoeffField p) (β : Qp p) (M : PadicCoeffField p) (hU : U ≤ M) (hβ : β ∈ M) : adjoinOverSubfield U β ≤ M := by
  intro x hx
  have hx' := (IntermediateField.mem_restrictScalars _).1 hx
  have hle : IntermediateField.adjoin U {β} ≤ IntermediateField.extendScalars hU := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hβ
  exact hle hx'

theorem finrank_adjoinOverSubfield (U : PadicCoeffField p) [FiniteDimensional ℚ_[p] U] {ϖ β : Qp p} {m : ℕ} (hϖ : IsUnif U ϖ)
    (hβ : β ^ m = ϖ) (hm : 0 < m) :
    Module.finrank ℚ_[p] (adjoinOverSubfield U β) = m * Module.finrank ℚ_[p] U := by
  have h1 : Module.finrank U (IntermediateField.adjoin U {β}) = m := by
    rw [IntermediateField.adjoin.finrank (PadicHodge.O.β_int hϖ hβ hm), PadicHodge.O.β_deg hϖ hβ hm]
  have h2 := Module.finrank_mul_finrank ℚ_[p] U (IntermediateField.adjoin U {β})
  rw [h1, mul_comm] at h2
  exact h2.symm
theorem norm_le_of_mem_adjoinOverSubfield (U : PadicCoeffField p) {ϖ β : Qp p} {m : ℕ} (hϖ : IsUnif U ϖ) (hβ : β ^ m = ϖ) (hm : 0 < m)
    (y : Qp p) (hy : y ∈ adjoinOverSubfield U β) (hy1 : ‖y‖ < 1) : ‖y‖ ≤ ‖β‖ := by
  obtain ⟨h0, h1⟩ := PadicHodge.O.β_lt hϖ hβ
  have hy' := (IntermediateField.mem_restrictScalars _).1 hy
  let y' : IntermediateField.adjoin U {β} := ⟨y, hy'⟩
  obtain ⟨q, h1q, h2q⟩ := (IntermediateField.adjoin.powerBasis (PadicHodge.O.β_int hϖ hβ hm)).exists_eq_aeval y'
  have h3 : q.natDegree < m := PadicHodge.O.β_deg hϖ hβ hm ▸ h1q
  have h4 : y = aeval β q := by
    change (y' : Qp p) = _
    rw [h2q]; exact (aeval_algHom_apply (IntermediateField.adjoin U {β}).val _ q).symm
  have hβm : ‖β‖ ^ m = ‖ϖ‖ := by rw [← norm_pow, hβ]
  by_cases hq : q.support.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty, Polynomial.support_eq_empty] at hq
    rw [h4, hq, map_zero, norm_zero]; exact norm_nonneg _
  have e : aeval β q = ∑ i ∈ q.support, (q.coeff i : Qp p) * β ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]; rfl
  have hs : ‖aeval β q‖ = q.support.sup' hq (fun i => ‖(q.coeff i : Qp p) * β ^ i‖) := by
    rw [e, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hq]
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact PadicHodge.O.term_ne hϖ hβ (mem_support_iff.1 ha) h ((le_natDegree_of_mem_supp _ hb).trans_lt h3)
    · exact (PadicHodge.O.term_ne hϖ hβ (mem_support_iff.1 hb) h ((le_natDegree_of_mem_supp _ ha).trans_lt h3)).symm
  obtain ⟨i, hi, hieq⟩ := Finset.exists_mem_eq_sup' hq (fun i => ‖(q.coeff i : Qp p) * β ^ i‖)
  have hyi : ‖y‖ = ‖(q.coeff i : Qp p)‖ * ‖β‖ ^ i := by rw [h4, hs, hieq, norm_mul, norm_pow]
  have him : i < m := (le_natDegree_of_mem_supp _ hi).trans_lt h3
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [pow_zero, mul_one] at hyi
    have := hϖ.2.2.2 _ (q.coeff 0).2 (hyi ▸ hy1)
    rw [hyi]
    calc ‖(q.coeff 0 : Qp p)‖ ≤ ‖ϖ‖ := this
      _ = ‖β‖ ^ m := hβm.symm
      _ ≤ ‖β‖ := pow_le_of_le_one h0.le h1.le hm.ne'
  · have ha : ‖(q.coeff i : Qp p)‖ ≤ 1 := by
      by_contra hlt
      push_neg at hlt
      have ha0 : (q.coeff i : Qp p) ≠ 0 := fun h => by rw [h, norm_zero] at hlt; linarith
      have hinv : ‖(((q.coeff i)⁻¹ : U) : Qp p)‖ < 1 := by
        rw [IntermediateField.coe_inv, norm_inv]; exact inv_lt_one_of_one_lt₀ hlt
      have h5 := hϖ.2.2.2 _ ((q.coeff i)⁻¹).2 hinv
      rw [IntermediateField.coe_inv, norm_inv] at h5
      have hapos : 0 < ‖(q.coeff i : Qp p)‖ := by linarith
      have h6 : 1 ≤ ‖(q.coeff i : Qp p)‖ * ‖β‖ ^ m := by
        rw [hβm]
        have := mul_le_mul_of_nonneg_left h5 hapos.le
        rwa [mul_inv_cancel₀ hapos.ne'] at this
      have h7 : ‖β‖ ^ m ≤ ‖β‖ ^ i := pow_le_pow_of_le_one h0.le h1.le him.le
      have h8 : 1 ≤ ‖y‖ := by
        rw [hyi]; exact h6.trans (mul_le_mul_of_nonneg_left h7 hapos.le)
      linarith
    rw [hyi]
    calc ‖(q.coeff i : Qp p)‖ * ‖β‖ ^ i ≤ 1 * ‖β‖ ^ i :=
          mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg _) _)
      _ = ‖β‖ ^ i := one_mul _
      _ ≤ ‖β‖ ^ 1 := pow_le_pow_of_le_one h0.le h1.le hipos
      _ = ‖β‖ := pow_one _
end ArtinAllFieldsProofs.UniformizerRootAdjunction
