import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.GeneratedField

noncomputable section

open Classical

namespace PadicSections.G.AlgebraicOfDependence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem x0_exists (C : Cv k Ω) (hC : C.IsCurveModel) (J : Finset C.F)
    (hJg : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) =
      C.FunctionSubfieldOver (k0 k k Ω)) :
    ∃ x₀ ∈ J, x₀ ∉ Set.range (algebraMap Ω C.F) := by
  by_contra h
  push_neg at h
  obtain ⟨u, huF, hu⟩ := PadicSections.G.exists_nonconstant C hC
  apply hu
  have huFL : u ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl huF)
  rw [← hJg] at huFL
  have hle : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (J : Set C.F)) ≤
      (algebraMap Ω C.F).fieldRange := by
    apply Subfield.closure_le.2
    rintro z (⟨a, -, rfl⟩ | hz)
    · exact ⟨a, rfl⟩
    · exact h z hz
  exact hle huFL

theorem alg_of_dep {A : Type} [Field A] {x y : A} (hx : Transcendental (⊥ : Subfield A) x)
    (hxy : ¬ AlgebraicIndependent (⊥ : Subfield A) ![x, y]) :
    IsAlgebraic (Algebra.adjoin (⊥ : Subfield A) ({x} : Set A)) y := by
  by_contra hy
  apply hxy
  let e : Fin 2 ≃ Unit ⊕ Unit :=
    { toFun := fun i => if i = 0 then Sum.inr () else Sum.inl ()
      invFun := fun s => Sum.elim (fun _ => 1) (fun _ => 0) s
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro s; cases s <;> rfl }
  have he : (Sum.elim (fun _ : Unit => y) (fun _ : Unit => x)) ∘ e = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [← he, algebraicIndependent_equiv, AlgebraicIndependent.sumElim_iff]
  refine ⟨(algebraicIndependent_unique_type_iff).2 hx, ?_⟩
  rw [algebraicIndependent_unique_type_iff]
  have hr : Set.range (fun _ : Unit => x) = {x} := Set.range_const
  rw [hr]
  exact hy

theorem isAlgebraic_adjoin_singleton_of_nonconstant {L0 : Type} [Field L0] [Algebra L0 Ω] (C : Cv k Ω) (hC : C.IsCurveModel) [Algebra L0 C.F]
    [IsScalarTower L0 Ω C.F]
    (hbot : ∀ r ∈ (⊥ : Subfield C.F), r ∈ Set.range (algebraMap L0 C.F)) (J : Finset C.F)
    (hJd : ∀ x ∈ J, ∀ y ∈ J, ¬ AlgebraicIndependent (⊥ : Subfield C.F) ![x, y])
    (x₀ : C.F) (hx₀ : x₀ ∈ J) (hx₀' : x₀ ∉ Set.range (algebraMap Ω C.F)) :
    ∀ y ∈ J, IsAlgebraic (Algebra.adjoin L0 ({x₀} : Set C.F)) y := by
  intro y hy
  have htr : Transcendental (⊥ : Subfield C.F) x₀ := by
    intro halg
    apply hx₀'
    apply hC.1.2.2
    refine PadicSections.G.isAlgebraic_of_range_le (T := (⊥ : Subfield C.F)) (U := Ω) (algebraMap Ω C.F).injective
      Subtype.val_injective ?_ halg
    intro r
    have : (r : C.F) ∈ (algebraMap Ω C.F).fieldRange := bot_le (a := (algebraMap Ω C.F).fieldRange) r.2
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu⟩
  have h1 := alg_of_dep htr (hJd x₀ hx₀ y hy)
  refine PadicSections.G.isAlgebraic_of_range_le (T := Algebra.adjoin (⊥ : Subfield C.F) ({x₀} : Set C.F))
    (U := Algebra.adjoin L0 ({x₀} : Set C.F)) Subtype.val_injective Subtype.val_injective ?_ h1
  rintro ⟨z0, hz0⟩
  have hr : z0 ∈ Algebra.adjoin L0 ({x₀} : Set C.F) := by
    induction hz0 using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨w, hw⟩ := hbot _ z.2
      rw [show algebraMap (⊥ : Subfield C.F) C.F z = (z : C.F) from rfl, ← hw]
      exact Subalgebra.algebraMap_mem _ w
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul a b _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  exact ⟨⟨_, hr⟩, rfl⟩

end PadicSections.G.AlgebraicOfDependence
