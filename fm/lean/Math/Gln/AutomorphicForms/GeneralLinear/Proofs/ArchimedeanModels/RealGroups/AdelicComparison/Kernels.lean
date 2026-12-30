import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.HaarMeasureAtInfinity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.Kernels₂
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanParameters

theorem main : AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → BoundedLevelElementsCompact := by
  intro hc ho k _ _ _ 𝕜 _ ι _ A n M ρ
  have Cm := hc k n
  obtain ⟨C, hC⟩ : ∃ C, ∀ w : ι → 𝕜, ‖w‖ ≤ max ρ 0 → ‖A.E.symm w‖ ≤ C := by
    obtain ⟨C, h⟩ := ((isCompact_closedBall (0 : ι → 𝕜) (max ρ 0)).image A.conti).isBounded.exists_norm_le
    exact ⟨C, fun w hw => h _ ⟨w, by simpa using hw, rfl⟩⟩
  have gvφ : ∀ (y : G k n) v, gv v ((jE (glInfiniteComponent y))⁻¹ * y) = gv v y := fun y v => by
    rw [map_mul, map_inv, (Cm.jE _).2 v, inv_one, one_mul]
  have giφ : ∀ y : G k n, glInfiniteComponent ((jE (glInfiniteComponent y))⁻¹ * y) = 1 := fun y => by
    rw [map_mul, map_inv, (Cm.jE _).1, inv_mul_cancel]
  have hset : {y : G k n | Near Set.univ 0 M ((jE (glInfiniteComponent y))⁻¹ * y) ∧ ∀ i, HasEntriesBoundedBy ρ (gA A i y)} =
      {y : G k n | (∀ v, (∀ a b, ‖(gv v y).val a b‖ ≤ 1 ∧ ‖(gv v y).inv a b‖ ≤ 1) ∧ ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v M.val‖) ∧
        ∀ i a b, ‖A.E ((glInfiniteComponent y).val a b) i‖ ≤ ρ ∧ ‖A.E ((glInfiniteComponent y).inv a b) i‖ ≤ ρ} := by
    ext y
    constructor
    · rintro ⟨hN, hB⟩
      refine ⟨fun v => ?_, fun i a b => hB i a b⟩
      have := hN.2.2 v
      rw [gvφ] at this
      exact ⟨(Cm.ko v _).1 this.1, this.2⟩
    · rintro ⟨hN, hB⟩
      refine ⟨⟨by rw [giφ, Units.val_one, sub_self, norm_zero], fun v hv => absurd (mem_univ v) hv, fun v => ?_⟩, fun i a b => hB i a b⟩
      rw [gvφ]
      exact ⟨(Cm.ko v _).2 (hN v).1, (hN v).2⟩
  rw [hset]
  have cv : ∀ v a b, Continuous fun y : G k n => (gv v y).val a b := fun v a b =>
    (Units.continuous_val.comp (Cm.cont.2.2 v)).matrix_elem a b
  have ci : ∀ v a b, Continuous fun y : G k n => (gv v y).inv a b := fun v a b =>
    (Units.continuous_coe_inv.comp (Cm.cont.2.2 v)).matrix_elem a b
  have dv : ∀ a b, Continuous fun y : G k n => (glInfiniteComponent y).val a b := fun a b =>
    (Units.continuous_val.comp Cm.cont.1).matrix_elem a b
  have di : ∀ a b, Continuous fun y : G k n => (glInfiniteComponent y).inv a b := fun a b =>
    (Units.continuous_coe_inv.comp Cm.cont.1).matrix_elem a b
  refine ((ho k n).cpt C).of_isClosed_subset ?_ ?_
  · simp only [setOf_and, setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun v => IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_)
      (isClosed_iInter fun a => isClosed_iInter fun b => ?_)) (isClosed_iInter fun i => isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_)
    · exact isClosed_le (cv v a b).norm continuous_const
    · exact isClosed_le (ci v a b).norm continuous_const
    · refine isClosed_le (Continuous.norm ?_) continuous_const
      simp only [Matrix.sub_apply]
      exact (cv v a b).sub continuous_const
    · exact isClosed_le (((continuous_apply i).comp (A.cont.comp (dv a b))).norm) continuous_const
    · exact isClosed_le (((continuous_apply i).comp (A.cont.comp (di a b))).norm) continuous_const
  · rintro y ⟨hN, hB⟩ a b
    have key : ∀ x : EE k, (∀ i, ‖A.E x i‖ ≤ ρ) → ‖x‖ ≤ C := fun x hx => by
      have := hC (A.E x) ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => (hx i).trans (le_max_left _ _))
      simpa using this
    exact ⟨⟨key _ fun i => (hB i a b).1, fun v => ((hN v).1 a b).1⟩, ⟨key _ fun i => (hB i a b).2, fun v => ((hN v).1 a b).2⟩⟩

end GeneralLinearForms.Proofs₂.Kernels₂
