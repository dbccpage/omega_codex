import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.SubfieldModel
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearIndependence

noncomputable section

open Classical

namespace PadicSections.G.PerfectUniversalDomain

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GeneratedSubfieldModel

theorem topP : TopP := by
  intro p k Ω _ _ _ hp hU C hC J hJg hJd K₁ _ _ _ _ _ hbot
  rw [eq_top_iff, ← hC.2.2.2.2.1]
  unfold Cv.FunctionSubfieldOver
  apply Subfield.closure_le.2
  rintro z (hz | ⟨a, -, rfl⟩)
  · have hz' : z ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hz)
    rw [← hJg] at hz'
    refine (Subfield.closure_le.2 ?_) hz'
    rintro w (⟨a, -, rfl⟩ | hw)
    · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    · exact Subfield.subset_closure (Or.inr (IntermediateField.subset_adjoin K₁ _ hw))
  · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)

theorem frP : FrP := by
  intro p k Ω _ _ _ hp hU C hC J hJg hJd K₁ _ _ _ _ _ hbot n x hx
  obtain ⟨x₀, hx₀J, hx₀'⟩ := PadicSections.G.AlgebraicOfDependence.x0_exists C hC J hJg
  have hJa := PadicSections.G.AlgebraicOfDependence.isAlgebraic_adjoin_singleton_of_nonconstant C hC hbot J hJd x₀ hx₀J hx₀'
  have hli : LinearIndependent K₁ (fun i => ((x i : Phi K₁ C J) : C.F)) :=
    hx.map' (Phi K₁ C J).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 := PadicSections.G.LinearDisjointnessTransfer.disj_gen (L0 := K₁) hC.1.2.2 (J : Set C.F) x₀ hx₀J hx₀' hJa
    (fun i => ((x i : Phi K₁ C J) : C.F)) (fun i => (x i).2) hli a
    (by simpa [Algebra.smul_def] using ha)
  intro i
  exact congrFun h0 i

theorem umP : UmP := by
  intro p k Ω _ _ _ hU K₁ _ _ _ _ _ hc
  obtain ⟨-, hk, hΩ, ht⟩ := hU
  have : IsAlgClosed k := hk.isAlgClosed
  refine ⟨hc, ⟨inferInstance, inferInstance⟩, hΩ, ?_⟩
  have : FaithfulSMul K₁ k := (faithfulSMul_iff_algebraMap_injective K₁ k).2 (algebraMap K₁ k).injective
  have : FaithfulSMul k Ω := (faithfulSMul_iff_algebraMap_injective k Ω).2 (algebraMap k Ω).injective
  rw [← trdeg_add_eq K₁ k (A := Ω)]
  exact ht.trans le_add_self

end PadicSections.G.PerfectUniversalDomain
