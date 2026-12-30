import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology

variable {p : ℕ} [Fact p.Prime]

theorem isCompact_closedBall_inter_LK (K : PField p) [FiniteDimensional ℚ_[p] K] (c : ℂ_[p]) (r : ℝ) :
    IsCompact (Metric.closedBall c r ∩ (CritCl.NormalClosureCoefficientField K : Set ℂ_[p])) := by
  let N := IntermediateField.normalClosure ℚ_[p] (↥K) (PadicAlgCl p)
  let φ : PadicAlgCl p →ₗ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).toLinearMap
  let M : Submodule ℚ_[p] ℂ_[p] := Submodule.map φ (Subalgebra.toSubmodule N.toSubalgebra)
  have hM : (M : Set ℂ_[p]) = (CritCl.NormalClosureCoefficientField K : Set ℂ_[p]) := by
    ext x
    simp [M, φ, N, CritCl.NormalClosureCoefficientField]
  have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule N.toSubalgebra) :=
    (inferInstance : FiniteDimensional ℚ_[p] N)
  have : FiniteDimensional ℚ_[p] M := inferInstance
  have : ProperSpace M := FiniteDimensional.proper ℚ_[p] M
  rw [← hM, Set.inter_comm, ← Subtype.image_preimage_coe (M : Set ℂ_[p]) (Metric.closedBall c r)]
  apply IsCompact.image _ continuous_subtype_val
  apply Metric.isCompact_of_isClosed_isBounded
  · exact Metric.isClosed_closedBall.preimage continuous_subtype_val
  · rw [Metric.isBounded_iff]
    refine ⟨2 * r, fun x hx y hy => ?_⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall] at hx hy
    rw [Subtype.dist_eq]
    calc dist (x : ℂ_[p]) y ≤ dist (x : ℂ_[p]) c + dist c y := dist_triangle _ _ _
      _ ≤ r + r := by rw [dist_comm c]; exact add_le_add hx hy
      _ = 2 * r := by ring

theorem exists_mem_nested_closedBalls (K : PField p) [FiniteDimensional ℚ_[p] K] {I : Type*} [Nonempty I]
    (h : I → ℂ_[p]) (rad : I → ℝ) (hL : ∀ i, h i ∈ CritCl.NormalClosureCoefficientField K) (h0 : ∀ i, 0 ≤ rad i)
    (hd : ∀ i j, ‖h i - h j‖ ≤ max (rad i) (rad j)) :
    ∃ c ∈ CritCl.NormalClosureCoefficientField K, ∀ i, ‖c - h i‖ ≤ rad i := by
  let t : I → Set ℂ_[p] := fun i => Metric.closedBall (h i) (rad i) ∩ (CritCl.NormalClosureCoefficientField K : Set ℂ_[p])
  have hsub : ∀ i j, rad i ≤ rad j → t i ⊆ t j := by
    rintro i j hij y ⟨hy, hyL⟩
    refine ⟨?_, hyL⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y - h j‖ = ‖(y - h i) + (h i - h j)‖ := by rw [sub_add_sub_cancel]
      _ ≤ max ‖y - h i‖ ‖h i - h j‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ rad j := max_le (hy.trans hij) ((hd i j).trans (max_le hij le_rfl))
  have hdir : Directed (fun x1 x2 => x1 ⊇ x2) t := by
    intro i j
    rcases le_total (rad i) (rad j) with hij | hij
    · exact ⟨i, subset_rfl, hsub i j hij⟩
    · exact ⟨j, hsub j i hij, subset_rfl⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir
    (fun i => ⟨h i, Metric.mem_closedBall_self (h0 i), hL i⟩)
    (fun i => isCompact_closedBall_inter_LK K _ _) (fun i => (isCompact_closedBall_inter_LK K _ _).isClosed)
  rw [Set.mem_iInter] at hc
  obtain ⟨_, hcL⟩ := hc (Classical.arbitrary I)
  refine ⟨c, hcL, fun i => ?_⟩
  have := (hc i).1
  rwa [Metric.mem_closedBall, dist_eq_norm] at this

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core
