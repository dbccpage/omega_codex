import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.FixedElements
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RegularAwayFromPoint
import Gln.AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.FreeImpliesDisjoint
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.PoleAtRationalPoint

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem inRiemannRochSpace_of_mem {F : Type} [Field F] [Algebra Ω F] (D : B.HDiv Ω F) {f : F}
    (hf : f ∈ B.LSp D) : B.InL D f := by
  let W : Submodule Ω F :=
    { carrier := {f | B.InL D f}
      add_mem' := fun {a b} ha hb V t ht =>
        le_trans (Valuation.map_add _ _ _) (max_le (ha V t ht) (hb V t ht))
      zero_mem' := fun V t ht => by simp
      smul_mem' := fun c a ha V t ht => by
        show V.1.valuation (c • a) ≤ _
        rw [Algebra.smul_def, map_mul]
        have hc : V.1.valuation (algebraMap Ω F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
        exact le_trans (mul_le_of_le_one_left' hc) (ha V t ht) }
  have : B.LSp D ≤ W := Submodule.span_le.2 (fun g hg => hg)
  exact this hf

theorem deg_single_one₃ {F : Type} [Field F] [Algebra Ω F] (V : B.HPlace Ω F) (hV : V.deg = 1) :
    B.HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hV]
  simp

theorem mem_k0 {K : Type} [Field K] [Algebra K Ω] {L : IntermediateField K Ω} [IsAlgClosed L]
    {a : Ω} (ha : IsAlgebraic L a) : a ∈ L := by
  have hint : IsIntegral L a := ha.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one L a h1
  rw [← hc]
  exact c.2

theorem pole_pt (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (p : ℕ) (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C : Cv k Ω)
    (hC : C.IsCurveModel) (V : C.CurvePlace₂) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver (k0 k k Ω)) (hfV : f ∉ V.1) :
    C.IsRationalPointOver (k0 k k Ω) V := by
  have : IsAlgClosed (k0 k k Ω) := PadicSections.G.isAlgClosed_constants₃ hU
  have hgv := (hGv p k k Ω hp hU C hC (k0 k k Ω)).2 V
  have hnGp : ¬ C.IsGenericPointOver (k0 k k Ω) V := fun h => hfV (hgv.1.1 h f hf)
  rw [hPv p k k Ω hp hU C hC (k0 k k Ω) V]
  intro g hg hgV
  have hgFL : g ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hg)
  have hmem : C.vl V g ∈ C.ptF (k0 k k Ω) V :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨g, hgFL, hgV, rfl⟩)
  exact mem_k0 (hgv.2.2.1 hnGp _ hmem)

end PadicSections.G.PoleAtRationalPoint
