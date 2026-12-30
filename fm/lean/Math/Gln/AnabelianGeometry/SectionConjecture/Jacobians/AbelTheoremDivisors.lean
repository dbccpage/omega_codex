import Gln.AnabelianGeometry.SectionConjecture.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory AlgebraicGeometry MonObj Polynomial MainClauses.AbelianCuspForms ProPGrothendieck.FW Multiplicative IntermediateField

namespace Abel
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem exists_zero {u : F} (hu : Transcendental κ u) : ∃ W : Pl κ F, u⁻¹ ∉ W.1 := by
  have : IsIntegrallyClosedIn (integralClosure κ F).toSubring F := inferInstanceAs (IsIntegrallyClosedIn (integralClosure κ F) F)
  have h : u⁻¹ ∉ (integralClosure κ F).toSubring := fun h => hu (IsAlgebraic.inv_iff.1 (IsIntegral.isAlgebraic h))
  obtain ⟨V, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn h
  exact ⟨⟨V, fun c => h1 (isIntegral_algebraMap (R := κ) (x := c)), fun e => h2 (e ▸ ValuationSubring.mem_top _)⟩, h2⟩

theorem val_lt_one {V : ValuationSubring F} {u : F} (h : u⁻¹ ∉ V) : V.valuation u < 1 :=
  (V.mem_nonunits_iff).1 (by simpa using (V.inv_mem_nonunits_iff (x := u⁻¹)).2 (Or.inr h))

theorem finite_adjoin (h : Fn κ F) {f : F} (hf : Transcendental κ f) : FiniteDimensional κ⟮f⟯ F := by
  have : Algebra.EssFiniteType κ F := fg_top_iff.1 h.1
  have : Algebra.EssFiniteType κ⟮f⟯ F := .of_comp κ _ _
  have h1 : AlgebraicIndependent κ fun _ : Unit => f := algebraicIndependent_unique_type_iff.2 hf
  have h2 := (h1.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [h.2]; simp)).isAlgebraic_field
  rw [Set.range_const] at h2
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem fn_of_finite (h : Fn κ F) (L : Type) [Field L] [Algebra κ L] [Algebra F L] [IsScalarTower κ F L] [FiniteDimensional F L] : Fn κ L := by
  have : Algebra.EssFiniteType κ F := fg_top_iff.1 h.1
  refine ⟨fg_top_iff.2 (.comp κ F L), ?_⟩
  rw [← trdeg_add_eq κ F (A := L), h.2, trdeg_eq_zero, add_zero]

theorem exists_closure (M F : Type) [Field M] [CharZero M] [Field F] [Algebra M F] [FiniteDimensional M F] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra M L) (_ : Algebra F L) (_ : IsScalarTower M F L), FiniteDimensional F L ∧ IsGalois M L ∧
      Nat.card (F →ₐ[M] L) = Module.finrank M F := by
  have : IsAlgClosure M (AlgebraicClosure F) := IsAlgClosure.ofAlgebraic M F _
  let L := normalClosure M F (AlgebraicClosure F)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Module.Finite.of_restrictScalars_finite M F L, {}, ?_⟩
  refine AlgHom.natCard_of_splits M F L fun x => ?_
  rw [← minpoly.algebraMap_eq (algebraMap F L).injective x]
  exact Normal.splits inferInstance _

theorem isDiv_inv {f : F} {D : Div κ F} (h : IsDiv f D) : IsDiv f⁻¹ (-D) :=
  ⟨inv_ne_zero h.1, fun V t ht => by rw [map_inv₀, h.2 V t ht, Finsupp.neg_apply, zpow_neg]⟩

theorem isDiv_zero [IsAlgClosed κ] {f : F} (h0 : f ≠ 0) (hf : IsAlgebraic κ f) : IsDiv f (0 : Div κ F) := by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one κ f (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible hf.isIntegral))
  refine ⟨h0, fun V t _ => ?_⟩
  rw [Finsupp.zero_apply, zpow_zero]
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [pos_iff_ne_zero] using h0)] at h2
  exact le_antisymm h1 h2

theorem adjoin_inv (f : F) : κ⟮f⁻¹⟯ = κ⟮f⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self κ f))) (adjoin_simple_le_iff.2 ?_)
  simpa using inv_mem (mem_adjoin_simple_self κ f⁻¹)

theorem zeros_sub_poles (D : Div κ F) : (D.filter fun V => 0 < D V) - ((-D).filter fun V => 0 < (-D) V) = D := by
  ext V
  rw [Finsupp.sub_apply, Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.neg_apply]
  split_ifs <;> omega

end Abel
end SectionsAndComplements.Jac
