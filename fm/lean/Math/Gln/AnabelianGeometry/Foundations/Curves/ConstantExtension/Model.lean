import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RationalPoints

noncomputable section

open Classical

namespace PadicSections.G.ModelUnderBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.JacobianBaseChangeParts PadicSections.G.PointsUnderBaseChange

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem restrictScalars_bot_eq_constants : (⊥ : IntermediateField k Ω).restrictScalars K = k0 K k Ω := by
  ext x
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot, mem_k0]
  exact Iff.rfl

theorem bot_le_constants : (⊥ : IntermediateField K Ω) ≤ k0 K k Ω := by
  intro x hx
  rw [IntermediateField.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  exact (mem_k0 _).2 ⟨algebraMap K k c, (IsScalarTower.algebraMap_apply K k Ω c).symm⟩

theorem f0_le (C : Cv K Ω) : C.F₀ ≤ C.FunctionSubfieldOver (k0 K k Ω) := fun x hx => Subfield.subset_closure (Or.inl hx)

def ringEquivFixedSubfield {F : Type} [Field F] (φ : F ≃+* F) : Subfield F where
  carrier := {f | φ f = f}
  mul_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha]
  inv_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem modelStableUnderBaseChange_of (hPv : PlaceDivisorSecondStatement) (hLD : PlaceDivisorFirstStatement) : ModelStableUnderBaseChange := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hC
  have hC' : C.IsCurveModel := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hpt : ∀ V : C.CurvePlace₂, C.IsRationalPointOver ⊥ V → (Cv.curveAlgebraicBaseChange k C).IsRationalPointOver ⊥ V := by
    intro V hV
    rw [pt_up, restrictScalars_bot_eq_constants]
    have e1 := (hPv p K k Ω hp hU C hC' ⊥ V).1 hV
    exact (hPv p K k Ω hp hU C hC' (k0 K k Ω) V).2 fun f hf hv => bot_le_constants (e1 f hf hv)
  refine ⟨h1, h2, h3, fun c => ?_, ?_, ?_, fun σ => ?_, hpt _ h8, fun V hV => hpt V (h9 V hV), h10, fun N => ?_⟩
  · exact Subfield.subset_closure (Or.inr ⟨algebraMap k Ω c, (mem_k0 _).2 ⟨c, rfl⟩, rfl⟩)
  · rw [rationalFunctionField_baseChange, IntermediateField.restrictScalars_top]; exact h5
  · intro n x hx hli
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg i
    by_contra hgi
    obtain ⟨π, hπ⟩ : ∃ π : Module.Dual (k0 K k Ω) Ω, π (g i) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hgi ((Module.forall_dual_apply_eq_zero_iff (k0 K k Ω) (g i)).1 hcon)
    have e := hLD p K k Ω hp hU C hC' (k0 K k Ω) π n g x hx hg
    have hc : ∀ j, ∃ c : k, algebraMap k Ω c = ((π (g j) : k0 K k Ω) : Ω) := fun j =>
      (mem_k0 _).1 (π (g j)).2
    choose c hc using hc
    have e2 : ∑ j, c j • x j = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) e
      rw [Algebra.smul_def]
      rw [← hc j]
      exact (Algebra.smul_def (algebraMap k Ω (c j)) (x j : C.F)).symm
    have := hli c e2 i
    apply hπ
    apply Subtype.ext
    rw [← hc i, this, map_zero]
    rfl
  · obtain ⟨a1, a2⟩ := h7 (restrictScalarsAutHom K k Ω σ)
    refine ⟨a1, ?_⟩
    have : C.FunctionSubfieldOver (k0 K k Ω) ≤ ringEquivFixedSubfield (C.lift (restrictScalarsAutHom K k Ω σ)).σ := by
      apply Subfield.closure_le.2
      rintro y (hy | ⟨a, ha, rfl⟩)
      · exact a2 y hy
      · show (C.lift (restrictScalarsAutHom K k Ω σ)).σ (algebraMap Ω C.F a) = algebraMap Ω C.F a
        rw [a1 a, restrictScalarsAutHom_fixes_base σ a ha]
    exact fun f hf => this hf
  · apply le_antisymm
    · exact (h11 N).le.trans (Submodule.span_mono (Set.inter_subset_inter_right _ (f0_le C)))
    · exact Submodule.span_le.2 Set.inter_subset_left

end PadicSections.G.ModelUnderBaseChange
