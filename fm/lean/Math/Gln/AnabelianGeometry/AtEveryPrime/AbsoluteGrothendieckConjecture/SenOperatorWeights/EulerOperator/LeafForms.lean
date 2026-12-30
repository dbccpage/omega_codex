import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ThickLeaves.Defs

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules

noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
variable (M : DatAtEveryPrime p)
variable {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])

theorem pointForm_zero_atEveryPrime (a : Fin M.h → ℤ_[p]) : M.bt G c b 0 a = ∑ k, G.θ k * G.io (form (c k) a) := rfl

theorem pointForm_succ_atEveryPrime (i : Fin m) (a : Fin M.h → ℤ_[p]) : M.bt G c b i.succ a = G.io (form (b i) a) := rfl

theorem pointForm_zero_single_atEveryPrime (l : Fin M.h) : M.bt G c b 0 (Pi.single l 1) = ∑ k, G.θ k * G.io (c k l) := by
  simp only [pointForm_zero_atEveryPrime, form_pi_single_one₂]

theorem pointForm_succ_single_atEveryPrime (i : Fin m) (l : Fin M.h) : M.bt G c b i.succ (Pi.single l 1) = G.io (b i l) := by
  rw [pointForm_succ_atEveryPrime, form_pi_single_one₂]
variable {G c b} {w : Fin m → ℤ} (hP : M.IsPt c b w)
include hP

theorem pointForm_linearIndependent_single_atEveryPrime :
    LinearIndependent G.CC fun i (l : Fin M.h) => M.bt G c b i (Pi.single l 1) := by
  classical
  have hl := Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := G.CC)).2 hP.2.2.2)
  rw [Fintype.linearIndependent_iff]
  intro x hx
  have h0 := hl (Sum.elim (fun k => x 0 * G.θ k) fun i => x i.succ) (by
    funext l
    have h1 := congrFun hx l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Pi.add_apply,
      pointForm_zero_single_atEveryPrime, pointForm_succ_single_atEveryPrime, Pi.zero_apply] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Pi.add_apply, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Pi.zero_apply]
    rw [← h1, Finset.mul_sum]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => c k ≠ 0) (by simp)
      fun k => x 0 * G.θ k * algebraMap ℂ_[p] G.CC (c k l), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · exact mul_assoc _ _ _
    · simp [not_not.1 hk])
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hP.1
  refine Fin.cases ?_ fun i => h0 (Sum.inr i)
  exact (mul_eq_zero.1 (h0 (Sum.inl ⟨k, hk⟩))).resolve_right (leafTheta_ne_zero G k)

theorem pointForm_linearIndependent_atEveryPrime : LinearIndependent G.CC (M.bt G c b) := linearIndependent_of_single_values (pointForm_linearIndependent_single_atEveryPrime M hP)

theorem pt_tan_atEveryPrime : M.Tan G.io (M.bt G c b) (Fin.cons 1 w) := by
  refine ⟨G.io_norm, rfl, fun i => ⟨(pointForm_linearIndependent_atEveryPrime M hP).ne_zero i, ?_⟩⟩
  refine Fin.cases ⟨fun a => ?_, fun l => ?_⟩ (fun i => ⟨fun a => ?_, fun l => ?_⟩) i
  · simp only [pointForm_zero_single_atEveryPrime]
    simp only [pointForm_zero_atEveryPrime, form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_zero_single_atEveryPrime, Finset.mul_sum, Fin.cons_zero, Int.cast_one, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrArg G.io (congrFun (M.sen 1 (c k) (hP.2.1 k)) l)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Int.cast_one, one_smul] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_succ_single_atEveryPrime]
    simp only [pointForm_succ_atEveryPrime, form, map_sum, map_mul]
  · have h1 := congrArg G.io (congrFun (M.sen (w i) (b i) (hP.2.2.1 i).2) l)
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast,
      pointForm_succ_single_atEveryPrime, Fin.cons_succ] using h1

end

end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
