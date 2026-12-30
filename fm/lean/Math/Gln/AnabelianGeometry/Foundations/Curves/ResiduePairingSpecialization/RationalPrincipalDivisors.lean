import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.SecondClause
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem regularAtNonrationalPlaces_holds : RegularAtNonrationalPlaces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC V hV f hf
  by_contra hfV
  have : IsAlgClosed (k0 K k Ω) := (Products₂.c0 p K k Ω hp hU).1.1
  have hgv := (genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 V
  have hng : ¬ C.IsGenericPointOver (k0 K k Ω) V := fun hg => hfV (hgv.1.1 hg f hf)
  apply hV
  refine (placeDivisorSecondStatement_holds p K k Ω hp hU C hC (k0 K k Ω) V).2 (fun g hg hgV => ?_)
  have hgL : g ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hg)
  have ha : C.vl V g ∈ C.ptF (k0 K k Ω) V :=
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨g, hgL, hgV, rfl⟩)
  have halg := hgv.2.2.1 hng _ ha
  have hi : IsIntegral (k0 K k Ω) (C.vl V g) := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible (k0 K k Ω) (minpoly.irreducible hi)
  obtain ⟨x, hx⟩ := minpoly.mem_range_of_degree_eq_one (k0 K k Ω) (C.vl V g) hdeg
  rw [← hx]; exact x.2

theorem principalDivisorsRational_holds : PrincipalDivisorsRational := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC E f D hfE hf0 hD N
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨G, hG, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C hC E
  have hN := (hG 0).1 (zero_mem G) N
  rw [zero_add] at hN
  unfold Cv.IsSpannedOverSubfield at hN ⊢
  refine le_antisymm ?_ (Submodule.span_le.2 (fun x hx => hx.1))
  intro g hg
  have hfg : f * g ∈ B.LSp (C.nInf N) := by
    by_cases hg0 : g = 0
    · rw [hg0, mul_zero]; exact zero_mem _
    obtain ⟨Dg, hDg⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hg0
    have h1 := (mem_riemannRochSpace_iff_neg_le_div hC.1 hDg _).1 hg
    have hDfg : B.IsDivOf Ω C.F (f * g) (D + Dg) := fun V t ht => by
      rw [map_mul, hD V t ht, hDg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
    refine (mem_riemannRochSpace_iff_neg_le_div hC.1 hDfg _).2 (fun V => ?_)
    have := h1 V
    simp only [Finsupp.add_apply] at this ⊢
    linarith
  rw [hN] at hfg
  have he : g = f⁻¹ * (f * g) := by field_simp
  rw [he]
  refine Submodule.span_induction (p := fun x _ => f⁻¹ * x ∈
      Submodule.span Ω ((B.LSp (D + C.nInf N) : Set C.F) ∩ C.FunctionSubfieldOver E)) ?_ ?_ ?_ ?_ hfg
  · intro x hx
    refine Submodule.subset_span ⟨?_, mul_mem (inv_mem hfE) hx.2⟩
    by_cases hx0 : x = 0
    · rw [hx0, mul_zero]; exact zero_mem _
    obtain ⟨Dx, hDx⟩ := PadicSections.G.CapCntZ.div_exists hC.1 hx0
    have h1 := (mem_riemannRochSpace_iff_neg_le_div hC.1 hDx _).1 hx.1
    have hDi : B.IsDivOf Ω C.F (f⁻¹ * x) (-D + Dx) := fun V t ht => by
      rw [map_mul, map_inv₀, hD V t ht, hDx V t ht, Finsupp.add_apply, Finsupp.neg_apply,
        zpow_add₀ (B.Voc_unif_ne_zero V ht), zpow_neg]
    refine (mem_riemannRochSpace_iff_neg_le_div hC.1 hDi _).2 (fun V => ?_)
    have := h1 V
    simp only [Finsupp.add_apply, Finsupp.neg_apply] at this ⊢
    linarith
  · rw [mul_zero]; exact zero_mem _
  · intro x y _ _ hx hy
    rw [mul_add]; exact add_mem hx hy
  · intro a x _ hx
    rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ a hx

end PadicSections.G.Mv
