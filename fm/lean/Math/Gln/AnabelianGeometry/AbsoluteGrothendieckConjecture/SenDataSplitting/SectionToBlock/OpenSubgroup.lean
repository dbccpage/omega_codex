import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.AlgebraicGenerators

namespace AbsoluteGrothendieck.W71.Pn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_setOf_pow_dvd₃ (k : ℕ) : IsOpen {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a} := by
  have : {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a} = Metric.closedBall 0 ((p : ℝ) ^ (-(k : ℤ))) := by
    ext a
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne'

def abKernelModPow {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  mul_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨M.V.mul_mem hv hw, fun i => ?_⟩
    rw [hadd v hv w hw]; exact dvd_add (hv' i) (hw' i)
  one_mem' := by
    refine ⟨M.V.one_mem, fun i => ?_⟩
    have h := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h
    have : M.ab 1 i = 0 := by linear_combination -h
    rw [this]; exact dvd_zero _
  inv_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨M.V.inv_mem hv, fun i => ?_⟩
    have h1 := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h1
    have h := congrFun (hadd v hv v⁻¹ (M.V.inv_mem hv)) i
    rw [mul_inv_cancel, Pi.add_apply] at h
    have : M.ab v⁻¹ i = -M.ab v i := by linear_combination -h - h1
    rw [this]; exact dvd_neg.mpr (hv' i)

theorem isOpen_abKernelModPow {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (hVo : IsOpen (M.V : Set X.F)) (hc : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F)) (k : ℕ) :
    IsOpen ((abKernelModPow M hadd k : Subgroup X.F) : Set X.F) := by
  have : ((abKernelModPow M hadd k : Subgroup X.F) : Set X.F) =
      ⋂ i, ((M.V : Set X.F) ∩ (fun y => M.ab y i) ⁻¹' {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a}) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hv'⟩ i; exact ⟨hv, hv' i⟩
    · intro h
      exact ⟨(h ⟨0, by omega⟩).1, fun i => (h i).2⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hc i).isOpen_inter_preimage hVo (isOpen_setOf_pow_dvd₃ k)

end
end AbsoluteGrothendieck.W71.Pn
