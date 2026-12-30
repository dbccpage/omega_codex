import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointMapFoxDerivatives
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem form_pi_single_one₂ {h : ℕ} (c : Fin h → ℂ_[p]) (l : Fin h) : form c (Pi.single l 1) = c l := by
  rw [form, Finset.sum_eq_single l (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem linearIndependent_of_single_values {CC : Type} [Field CC] {h : ℕ} {ι : Type} {β : ι → (Fin h → ℤ_[p]) → CC}
    (hβ : LinearIndependent CC fun i (l : Fin h) => β i (Pi.single l 1)) : LinearIndependent CC β :=
  LinearIndependent.of_comp (LinearMap.funLeft CC CC fun l : Fin h => (Pi.single l 1 : Fin h → ℤ_[p])) hβ

variable (M : Dat p)

theorem tangent_linearIndependent_single {CC : Type} [NontriviallyNormedField CC] {io : ℂ_[p] →+* CC}
    {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ} (hT : M.Tan io β w)
    (hw : Function.Injective w) : LinearIndependent CC fun i (l : Fin M.h) => β i (Pi.single l 1) := by
  have := charZero_leafField io
  refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (M.N.map io)) (fun i => (w i : CC))
    (fun i j hij => hw (Int.cast_injective hij)) _ fun i => ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 => ?_⟩
  · funext l
    simpa [Matrix.mulVec, dotProduct] using (hT.2.2 i).2.2 l
  · refine (hT.2.2 i).1 (funext fun a => ?_)
    rw [(hT.2.2 i).2.1 a]
    exact Finset.sum_eq_zero fun l _ => by rw [show β i (Pi.single l 1) = 0 from congrFun h0 l, mul_zero]

theorem tangent_forms_linearIndependent {CC : Type} [NontriviallyNormedField CC] {io : ℂ_[p] →+* CC}
    {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ} (hT : M.Tan io β w)
    (hw : Function.Injective w) : LinearIndependent CC β := linearIndependent_of_single_values (tangent_linearIndependent_single M hT hw)

theorem plane_inj (b : ℕ) : Function.Injective (![1, -(b : ℤ)] : Fin 2 → ℤ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> omega

variable {g : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])

theorem pointForm_zero (a : Fin M.h → ℤ_[p]) : M.bt G c b 0 a = ∑ k, G.θ k * G.io (form (c k) a) := rfl
theorem pointForm_succ (i : Fin m) (a : Fin M.h → ℤ_[p]) : M.bt G c b i.succ a = G.io (form (b i) a) := rfl
theorem pointForm_zero_single (l : Fin M.h) : M.bt G c b 0 (Pi.single l 1) = ∑ k, G.θ k * G.io (c k l) := by
  simp only [pointForm_zero, form_pi_single_one₂]
theorem pointForm_succ_single (i : Fin m) (l : Fin M.h) : M.bt G c b i.succ (Pi.single l 1) = G.io (b i l) := by
  rw [pointForm_succ, form_pi_single_one₂]

theorem leafTheta_ne_zero (k : Fin g) : G.θ k ≠ 0 := fun h0 => by
  have := AbsoluteGrothendieck.W71.Ch.norm_le_norm_sum_gaussVariable_mul G (Pi.single k 1) k
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), h0] at this
  norm_num at this

variable {G c b} {w : Fin m → ℤ} (hP : M.IsPt c b w)
include hP

theorem pointForm_linearIndependent_single :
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
      pointForm_zero_single, pointForm_succ_single, Pi.zero_apply] at h1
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

theorem pointForm_linearIndependent : LinearIndependent G.CC (M.bt G c b) := linearIndependent_of_single_values (pointForm_linearIndependent_single M hP)

theorem pt_tan : M.Tan G.io (M.bt G c b) (Fin.cons 1 w) := by
  refine ⟨G.io_norm, rfl, fun i => ⟨(pointForm_linearIndependent M hP).ne_zero i, ?_⟩⟩
  refine Fin.cases ⟨fun a => ?_, fun l => ?_⟩ (fun i => ⟨fun a => ?_, fun l => ?_⟩) i
  · simp only [pointForm_zero_single]
    simp only [pointForm_zero, form, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_zero_single, Finset.mul_sum, Fin.cons_zero, Int.cast_one, one_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := congrArg G.io (congrFun (M.sen 1 (c k) (hP.2.1 k)) l)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Int.cast_one, one_smul] at h1
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [pointForm_succ_single]
    simp only [pointForm_succ, form, map_sum, map_mul]
  · have h1 := congrArg G.io (congrFun (M.sen (w i) (b i) (hP.2.2.1 i).2) l)
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul, map_intCast,
      pointForm_succ_single, Fin.cons_succ] using h1

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
