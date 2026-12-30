import Gln.Functoriality.Statements.PadicGroups.Segments.GeometricLemmaUnits
import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField
namespace JointExponentGeometricLemma
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Red (mu lv nT tensorBlockRep BlockJacquetDatum smooth_ten irred_ten ind_eq emb_eq DB_phi_eq_levi lev_single lev_val)
open LocalHarmonicAnalysis.Jac (glD tG smooth_nS SS' leviInducedRepresentation smooth_leviInducedRepresentation dl_inv_eq_one_of_mem_G0 tw_apply)
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasInvariantEigenfunctional Ex S lt)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent exponent_tensor_split sum_S)
open AdmissibleField.UnramifiedLineDominance (dgU Nil XEu)
open WeilDeligneTheory (Pt)
open scoped TensorProduct
variable {x : Pt}
theorem diagUnit_mem_integralGL {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) : dgU μ u ∈ IntegralGLSubgroup x.v ι := by
  have e : ∀ a, ‖((u ^ μ a : x.Kˣ) : x.K)‖ = 1 := fun a => by rw [Units.val_zpow_eq_zpow_val, norm_zpow, hu, _root_.one_zpow]
  refine mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
  · show ‖diagonal (fun a => ((u ^ μ a : x.Kˣ) : x.K)) a b‖ ≤ 1
    rw [diagonal_apply]; split_ifs
    · exact (e a).le
    · simp
  · show ‖(diagonal (fun a => ((u ^ μ a : x.Kˣ) : x.K))).det‖ = 1
    rw [det_diagonal, norm_prod]; exact Finset.prod_eq_one fun a _ => e a
theorem levi_diagUnit {n : ℕ} (β : Blocks n) (κ : Fin n → ℤ) (u : x.Kˣ) :
    β.levi (fun i => dgU (fun a : β.B i => κ a.1) u) = dgU κ u := Units.ext (Matrix.ext fun a b => by
  by_cases e : β.blk b = β.blk a
  · exact (lev_val β _ _ ⟨a, rfl⟩ ⟨b, e⟩).trans (by simp [dgU, diagonal_apply])
  · exact (dif_neg e).trans (diagonal_apply_ne _ (by rintro rfl; exact e rfl)).symm)
end JointExponentGeometricLemma
open JointExponentGeometricLemma SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB in
open AutomorphicRepresentationsGL.Red (mu lv nT tensorBlockRep BlockJacquetDatum smooth_ten ind_eq) in
open LocalHarmonicAnalysis.Jac (glD tG smooth_nS leviInducedRepresentation smooth_leviInducedRepresentation dl_inv_eq_one_of_mem_G0 tw_apply) in
open AdmissibleField.UnramifiedLineDominance (dgU) in
theorem geometric_lemma_units : AdmissibleField.UnramifiedLineDominance.GeometricLemmaWithUnits := by
  intro x n β σ ρ μ y g sq h
  obtain ⟨z, l, l0, h1, h2, h3, nz⟩ := h
  obtain ⟨A, a, hA, T, t1, t2⟩ := sq
  let ev : AutomorphicComparison.GLv (Fin n) x.v → ℂ → Prop := fun g c => (g = (glD x.v (Fin n)).t μ ∧ c = z) ∨
    ((∃ k : {u : x.Kˣ // ‖(u : x.K)‖ = 1}, g = dgU μ k.1) ∧ c = 1)
  have q : IsJointExponent hA.rep (unipotentRadicalGL μ (Fv _ x.v)) ev := by
    refine isJointExponent_of_linearForm (l := l ∘ₗ T ∘ₗ A.subtype) (fun e => l0 (LinearMap.ext fun y => ?_)) (fun u hu y => ?_) fun g c e y => ?_
    · obtain ⟨f, hf, rfl⟩ := t1.ge (Submodule.mem_top (x := y))
      exact LinearMap.congr_fun e ⟨f, hf⟩
    · have := t2 u y.1 y.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, this, h1 u hu]
    · have := t2 g y.1 y.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, this]
      rcases e with ⟨rfl, rfl⟩ | ⟨⟨k, rfl⟩, rfl⟩
      · rw [LocalHarmonicAnalysis.SquareIntegrableExponents.gl_t, h2]
      · rw [h3 _ k.2, one_mul]
  have sm : Smooth hA.rep := LocalHarmonicAnalysis.Jac.rep_smooth _ fun _ h => (AutomorphicRepresentationsGL.Lc.mem_I.1 (a h)).1
  have q' : IsJointExponent (leviInducedRepresentation β.levi ((glD x.v _).U (mu β)) (nT σ)) ((glD x.v _).U μ) ev :=
    IsJointExponent.inj ((glD x.v _).exh trivial) sm (smooth_leviInducedRepresentation _) (T := Submodule.inclusion (a.trans (ind_eq σ).ge))
      (fun _ _ _ => rfl) (Submodule.inclusion_injective _) q
  obtain ⟨s, w, p, e, hu⟩ := geo_gl g
    (fun k : {u : x.Kˣ // ‖(u : x.K)‖ = 1} => dgU μ k.1) (fun k a => ((k.1 ^ μ a : x.Kˣ) : x.K)) (fun _ => rfl)
    (fun k => diagUnit_mem_integralGL μ k.2) (fun k a b e => by rw [e]) q'
  refine ⟨s, w, p, ?_, fun u un ζ hζ => ?_⟩
  · have := (Real.rpow_right_inj (residueCard_pos₃ x.v) (one_lt_residueCard₇ x.v).ne').1 (nz.symm.trans e)
    linarith
  · have el := levi_diagUnit β (μ ∘ s) u
    have ex := hu ⟨u, un⟩ (fun i => dgU (fun a : β.B i => (μ ∘ s) a.1) u) (congrArg Units.val el)
    have mK : (fun i => dgU (fun a : β.B i => (μ ∘ s) a.1) u) ∈ (BlockJacquetDatum x.v β).K := by
      show β.levi _ ∈ IntegralGLSubgroup x.v _
      rw [el]; exact diagUnit_mem_integralGL _ un
    refine GeneralisedEigenvalueModulo.ex ?_ ex
    rw [show nT σ _ = tensorBlockRep σ _ from LinearMap.ext fun y => by
      rw [tw_apply, dl_inv_eq_one_of_mem_G0 ((BlockJacquetDatum x.v β).K_le_G0 mK), Units.val_one, one_smul]]
    exact generalisedEigenvalueModulo_tensor hζ
end AdmissibleField
