import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Constants
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.AxLemma

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem mem_range_of_fixed (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {x : ℂ_[p]} (hx : ∀ σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, ∀ y : PadicAlgCl p,
      ‖x - (σ y : PadicAlgCl p)‖ = ‖x - y‖) :
    x ∈ LinearMap.range ((IsScalarTower.toAlgHom ℚ_[p] _ ℂ_[p]).comp L.val).toLinearMap := by
  refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (1 + (p : ℝ) ^ (∑' n, AxLemma₅.loss p n) * 2)
  obtain ⟨y, hy⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x hδ
  have hdist (a b : PadicAlgCl p) : ‖a - b‖ = dist (a : ℂ_[p]) b := by
    rw [UniformSpace.Completion.dist_eq, dist_eq_norm]
  obtain ⟨a, ha⟩ := AxLemma₅.exists_norm_sub_le (L := L) (δ := 2 * δ) (x := y) p
    (fun σ => norm_algEquiv_apply (σ.restrictScalars ℚ_[p])) fun σ => by
      have h := hx σ y
      rw [← dist_eq_norm, ← dist_eq_norm] at h
      rw [hdist]
      exact (dist_triangle_left _ _ x).trans (by linarith)
  rw [hdist] at ha
  exact ⟨(algebraMap L (PadicAlgCl p) a : PadicAlgCl p), ⟨a, rfl⟩,
    (dist_triangle x y _).trans_lt (by linarith)⟩

variable {X : Curve p} {Y : X.Cover} {z : ValuationSubring X.Ω}

theorem exists_submodule_fixed (hY : X.IsEtale Y) (hz : X.IsRational Y z) :
    ∃ K : Submodule ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧
      Module.finrank ℚ_[p] K ≤ Module.finrank ℚ_[p] X.k * Module.finrank X.F ↥(Y ⊓ X.geometric) ∧
      ∀ x, (∀ σ ∈ Y.fixingSubgroup, σ • z = z → complexAction X σ x = x) → x ∈ K := by
  obtain ⟨K, hK⟩ := exists_baseChange_eq (inf_le_right : Y ⊓ X.geometric ≤ _)
  have hdeg : Module.finrank X.F ↥(Y ⊓ X.geometric) = Module.finrank X.k K := hK ▸ finrank_baseChange K
  have := (hY.of_le (inf_le_left : Y ⊓ X.geometric ≤ _)).finite
  have : FiniteDimensional X.k K := .of_finrank_pos (hdeg ▸ Module.finrank_pos)
  obtain ⟨L, _, hrank, hL⟩ := exists_closureEquiv_image K
  rw [hdeg, ← hrank]
  refine ⟨_, ?_, ?_, fun x hx => mem_range_of_fixed L fun τ => ?_⟩
  · infer_instance
  · exact LinearMap.finrank_range_le _
  let τ' := (closureEquiv X).trans (τ.toRingEquiv.trans (closureEquiv X).symm)
  have hτ (a) (ha : a ∈ K) : τ' a = a := (closureEquiv X).symm_apply_eq.2 (τ.commutes ⟨_, hL a ha⟩)
  obtain ⟨σ, hσ⟩ := X.restrictConstants_surjective (.ofRingEquiv (f := τ') fun a => hτ _ (K.algebraMap_mem a))
  obtain ⟨δ, hδ, hδz, hδσ⟩ := hz.exists_smul_eq (σ := σ) (by
    rw [← hK, mem_fixingSubgroup_baseChange, hσ]
    exact fun a => hτ a a.2)
  refine (closureEquiv X).surjective.forall.2 fun a => ?_
  rw [← toComplex_apply, ← norm_complexAction δ (x - toComplex X a), map_sub, hx δ hδ hδz,
    complexAction_toComplex, restrictConstants_eq_iff.2 hδσ, hσ, toComplex_apply]
  simp [τ']

end MainClauses.AnabelianReciprocity.PadicSection.Forms
