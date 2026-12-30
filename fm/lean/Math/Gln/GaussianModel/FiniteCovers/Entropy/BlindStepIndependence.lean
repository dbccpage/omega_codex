import Gln.GaussianModel.FiniteCovers.Entropy.LeadingDigits
import Gln.GaussianModel.FiniteCovers.Entropy.FlagIndependence

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Filter Topology MeasureTheory

namespace Model
variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} [Finite Ω] {α : Type*} (M : Model G Ω) (B : ℕ) [NeZero B]
  {x : Ω → UnitAddCircle} {k : Ω → α}

theorem meanOn_neg_lead (f : x.FactorsThrough k) (t : ℝ) : (M.neg k).meanOn (M.lead B x t) = 0 := by
  have le t : 0 ≤ -(M.neg k).meanOn (M.lead B x t) := by
    rw [neg_nonneg, ← pair_ind, pair_comm]
    refine M.pair_neg_nonpos fun M' r γ h => ?_
    have e : M'.gate γ • M.lead B x = M.lead B x := by
      rw [← r, lead_restrict, gate_smul_leadingDigit]; exact congrArg _ (funext fun a => f (by simpa using (h (γ.symm a)).symm))
    refine DFunLike.ext _ _ fun s => ?_
    rw [Aut.smul_apply, ind_apply]
    split_ifs
    exacts [by simp, by rw [← Aut.smul_apply, e], by simp]
  have i := integrates_pair (M.neg k) (M.lead B x)
  simp only [mean_neg, ite_self, sub_zero, pair_comm (M.neg k), M.pair_lead_neg B f] at i
  have ae := (integral_eq_zero_iff_of_nonneg le i.integrable.neg).1 (by rw [integral_neg, i.eq, neg_zero])
  refine tendsto_nhds_unique_of_frequently_eq (((M.neg k).continuous_meanOn.tendsto _).comp ((M.lead B x).tendsto_left t)) tendsto_const_nhds ?_
  refine (nhdsLE_basis_Icc.frequently_iff).2 fun a l => ?_
  obtain ⟨s, e, m⟩ := (Measure.dense_of_ae ae).exists_between l
  exact ⟨s, Set.Ioo_subset_Icc_self m, neg_eq_zero.1 e⟩

theorem pair_comp_lead_neg (f : x.FactorsThrough k) {φ} (h : Score φ) : pair ((M.lead B x).comp φ h) (M.neg k) = 0 := by
  have e t : (M.neg k).meanOn ((M.lead B x).comp φ h t) = 0 := by
    rw [comp_eq_on, Flag.on]; split_ifs <;> simp [M.meanOn_neg_lead B f]
  simpa [e, pair_comm] using (integrates_pair (M.neg k) ((M.lead B x).comp φ h)).eq.symm

end Model
end FiniteCoverTheory.Entropy
