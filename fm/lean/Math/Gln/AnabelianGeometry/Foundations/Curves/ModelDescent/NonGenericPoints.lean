import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.Model
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.CoefficientProjection
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.RationalLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.RiemannRochSpaces

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace NongenericPointRational

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem unif_eq {C : Cv k Ω} {W : C.CurvePlace₂} {t t' : C.F} (ht : B.IsUnif W t) (ht' : B.IsUnif W t') :
    W.1.valuation t = W.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem unif_ne_const {C : Cv k Ω} {W : C.CurvePlace₂} {t : C.F} (ht : B.IsUnif W t) (a : Ω) :
    t ≠ algebraMap Ω C.F a := by
  rintro rfl
  by_cases ha : a = 0
  · subst ha
    obtain ⟨x, hx⟩ : ∃ x : C.F, x ∉ W.1 := by
      by_contra h
      push_neg at h
      exact W.2.2 (eq_top_iff.2 fun x _ => h x)
    have hx0 : x ≠ 0 := fun h => hx (h ▸ W.1.zero_mem)
    have h1 : W.1.valuation x⁻¹ < 1 := by
      rw [map_inv₀]
      have : 1 < W.1.valuation x := by
        by_contra h2; push_neg at h2
        exact hx ((ValuationSubring.valuation_le_one_iff _ _).1 h2)
      exact inv_lt_one_of_one_lt₀ this
    have h2 := ht.2 _ h1
    rw [map_zero, map_zero] at h2
    have := le_antisymm h2 zero_le'
    rw [map_inv₀, inv_eq_zero, map_eq_zero] at this
    exact hx0 this
  · have h1 := ht.1
    have h3 : W.1.valuation (algebraMap Ω C.F a⁻¹) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (W.2.1 a⁻¹)
    have h4 : W.1.valuation (algebraMap Ω C.F a * algebraMap Ω C.F a⁻¹) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le h1 h3
    rw [← map_mul, mul_inv_cancel₀ ha, map_one, map_one] at h4
    exact lt_irrefl _ h4

theorem not_generic_of_isUnif {C : Cv k Ω} {W : C.CurvePlace₂} {t : C.F} (htk : t ∈ C.FunctionSubfieldOver (k0 k k Ω)) (ht : B.IsUnif W t) :
    ¬ C.IsGenericPointOver (k0 k k Ω) W := by
  intro h
  refine h t htk (fun ⟨a, _, ha⟩ => unif_ne_const ht a ha.symm) ⟨?_, 0, (k0 k k Ω).zero_mem, ?_⟩
  · exact (ValuationSubring.valuation_le_one_iff _ _).1 ht.1.le
  · simpa using ht.1

theorem rationalPoint_of_not_generic (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU' : IsUniversalDomain p k k Ω) (C : Cv k Ω)
    (hC : C.IsCurveModel) (W : C.CurvePlace₂) (hW : ¬ C.IsGenericPointOver (k0 k k Ω) W) : C.IsRationalPointOver (k0 k k Ω) W := by
  have hk := hU'.2.1
  have hcl := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := k) (k := k) (Ω := Ω) hk.isAlgebraic hk.isAlgClosed
  have hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := ⟨hcl.1, by
    have h2 : Algebra.trdeg k (k0 k k Ω) = 0 := hcl.2
    rw [h2]; exact Cardinal.aleph0_pos⟩
  have hle := PadicSections.G.Mv.RationalPointLift.pointField_le_of_not_generic hp hU' hC hCl le_rfl hW
  refine (hPv p k k Ω hp hU' C hC _ W).2 fun f hf hfW => hle ?_
  exact IntermediateField.subset_adjoin _ _
    (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfW, rfl⟩)

end NongenericPointRational

end PadicSections.G.Mv
