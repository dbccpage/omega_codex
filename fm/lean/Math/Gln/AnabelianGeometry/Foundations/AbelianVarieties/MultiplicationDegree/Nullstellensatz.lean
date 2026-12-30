import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.NullstellensatzPoint

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem exists_algHom_eq_zero_of_not_isUnit₂ {F Ω : Type} [Field F] [IsAlgClosed F] [Field Ω] [Algebra F Ω]
    (A : Subalgebra F Ω) [Algebra.FiniteType F A] (x : A) (hx : ¬ IsUnit x) :
    ∃ φ : A →ₐ[F] F, φ x = 0 := by
  have hne : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact hx
  obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType F (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F m) (Ideal.Quotient.mkₐ_surjective F m)
  have : Module.Finite F (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (A ⧸ m)
  have : Algebra.IsIntegral F (A ⧸ m) := Algebra.IsIntegral.of_finite F (A ⧸ m)
  have hne2 : Nonempty ((A ⧸ m) →ₐ[F] F) :=
    IntermediateField.nonempty_algHom_of_adjoin_splits
      (fun y _ => ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩)
      (IntermediateField.adjoin_univ F (A ⧸ m))
  refine ⟨(Classical.choice hne2).comp (Ideal.Quotient.mkₐ F m), ?_⟩
  have : Ideal.Quotient.mkₐ F m x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hxm (Ideal.subset_span rfl))
  rw [AlgHom.comp_apply, this, map_zero]

theorem sTo_mul {Ω : Type} [Field Ω] (s : Sp Ω) {a b a' b' : Ω} (h1 : s.SpecializesTo₂ a b) (h2 : s.SpecializesTo₂ a' b') :
    s.SpecializesTo₂ (a * a') (b * b') := by
  obtain ⟨ha, rfl⟩ := h1
  obtain ⟨ha', rfl⟩ := h2
  exact ⟨mul_mem ha ha', by rw [← map_mul]; rfl⟩

theorem sTo_one {Ω : Type} [Field Ω] (s : Sp Ω) {b : Ω} (h : s.SpecializesTo₂ 1 b) : b = 1 := by
  obtain ⟨h1, rfl⟩ := h
  have : (⟨1, h1⟩ : s.w) = 1 := rfl
  rw [this, map_one]

end PadicSections.G.NullstellensatzPoint
