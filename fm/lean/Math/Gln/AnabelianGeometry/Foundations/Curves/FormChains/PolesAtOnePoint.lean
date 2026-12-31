import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PointsOfForm
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.DualBasis

noncomputable section

open Classical

namespace PadicSections.G.GeneratorsFromValues

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm

def OnePointPoleFunctionsGenerate : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ V₀ : C.CurvePlace₂, C.IsRationalPointOver (k0 k k Ω) V₀ → ∃ N : ℕ,
    Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪
      ((B.LSp ((N : ℤ) • C.pnt V₀) : Set C.F) ∩ (C.FunctionSubfieldOver (k0 k k Ω) : Set C.F))) = C.FunctionSubfieldOver (k0 k k Ω) ∧
    B.LSp ((N : ℤ) • C.pnt V₀) = Submodule.span Ω
      ((B.LSp ((N : ℤ) • C.pnt V₀) : Set C.F) ∩ (C.FunctionSubfieldOver (k0 k k Ω) : Set C.F))

def OnePointPoleStatement : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ (V₀ : C.CurvePlace₂) (N : ℕ) (S : Set C.CurvePlace₂), S.Infinite →
    ∃ (r : ℕ) (P : Fin r → C.CurvePlace₂) (f : Fin r → C.F), (∀ a, P a ∈ S ∧ P a ≠ V₀) ∧
      (∀ b, f b ∈ B.LSp ((N : ℤ) • C.pnt V₀)) ∧ LinearIndependent Ω f ∧
      (∀ a, ∀ u ∈ B.LSp ((N : ℤ) • C.pnt V₀), u ∈ (P a).1) ∧
      ∀ u ∈ B.LSp ((N : ℤ) • C.pnt V₀), u = ∑ b, C.vl (P b) u • f b

def RiemannRochSpaceSpannedBySubfield : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
  ∀ F : ℕ → Subfield C.F, (∀ i, F (i + 1) ≤ F i) → (∀ i, IsFormOver₂ C (Lpw p i L) (F i)) →
  ∀ (s₀ : ℕ) (S : Set C.CurvePlace₂),
    (∀ V ∈ S, C.IsRationalPointOver (k0 k k Ω) V ∧ ∀ j, FPt C (F (j + s₀)) (Lpw p j L) V) →
  ∀ V₀ ∈ S, ∀ (N j : ℕ), ∃ F' : Subfield C.F, F' ≤ F j ∧
    B.LSp ((N : ℤ) • C.pnt V₀) = Submodule.span Ω
      ((B.LSp ((N : ℤ) • C.pnt V₀) : Set C.F) ∩ (F' : Set C.F)) ∧
    ∀ V ∈ S, V ≠ V₀ → ∀ f ∈ F', f ∈ V.1 → algebraMap Ω C.F (C.vl V f) ∈ F'

theorem value_mem_of_rationalPoint {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L V) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L)
    (hfV : f ∈ V.1) : C.vl V f ∈ L := by
  obtain ⟨a, haL, ha⟩ := hV.2 f hf hfV
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, ha⟩
  have hvl : C.vl V f = Classical.choose hex := by
    unfold Cv.vl
    rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have heq : Classical.choose hex = a := by
    by_contra hne
    set a' := Classical.choose hex
    set c := algebraMap Ω C.F (a - a')
    have hc : V.1.valuation c < 1 := by
      have : c = (f - algebraMap Ω C.F a') - (f - algebraMap Ω C.F a) := by
        simp only [c, map_sub]
        ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hspec ha)
    have hne' : a - a' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hinv : V.1.valuation c⁻¹ ≤ 1 := by
      rw [show c⁻¹ = algebraMap Ω C.F (a - a')⁻¹ from (map_inv₀ _ _).symm]
      exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
    have h1 : V.1.valuation (c * c⁻¹) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hinv) hc
    have hc0 : c ≠ 0 := by
      simp only [c]
      exact (map_ne_zero _).2 hne'
    rw [mul_inv_cancel₀ hc0, map_one] at h1
    exact lt_irrefl _ h1
  rw [hvl, heq]
  exact haL

theorem algebraMap_value_mem_functionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L V) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L)
    (hfV : f ∈ V.1) : algebraMap Ω C.F (C.vl V f) ∈ C.FunctionSubfieldOver L :=
  Subfield.subset_closure (Or.inr ⟨_, value_mem_of_rationalPoint C L V hV f hf hfV, rfl⟩)

theorem gens_of (hA : OnePointPoleFunctionsGenerate) (hB : OnePointPoleStatement) (hC' : RiemannRochSpaceSpannedBySubfield) : Gens := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hAr F hF hFm s₀ S hS hSp
  obtain ⟨V₀, hV₀S⟩ := hS.nonempty
  have hV₀ : C.IsRationalPointOver (k0 k k Ω) V₀ := (hSp V₀ hV₀S).1
  obtain ⟨N, hgen, hspan0⟩ := hA p k Ω hp hU C hC V₀ hV₀
  set U := B.LSp ((N : ℤ) • C.pnt V₀) with hUdef
  obtain ⟨r, P, f, hP, hfU, hli, hreg, hexp⟩ := hB p k Ω hp hU C hC V₀ N S hS
  have hfi : ∀ b i, f b ∈ F i := by
    intro b i
    obtain ⟨F', hF'le, hF'span, hF'val⟩ := hC' p k Ω hp hU C hC hg L hL hAr F hF hFm s₀ S hSp V₀ hV₀S N i
    exact hF'le (PadicSections.G.InverseMatrixDualMembership.dual_mem U (fun a => C.vl (P a)) f hfU hli hexp F' hF'span
      (fun w hw hwF a => hF'val (P a) (hP a).1 (hP a).2 w hwF (hreg a w hw)) b)
  have hfk : ∀ b, f b ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
    intro b
    exact PadicSections.G.InverseMatrixDualMembership.dual_mem U (fun a => C.vl (P a)) f hfU hli hexp _ hspan0
      (fun w hw hwF a => algebraMap_value_mem_functionsOver C _ (P a) (hSp (P a) (hP a).1).1 w hwF (hreg a w hw)) b
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · apply le_antisymm
    · apply Subfield.closure_le.2
      rintro z (⟨a, ⟨c, rfl⟩, rfl⟩ | hz)
      · exact Subfield.subset_closure (Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩)
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
        obtain ⟨b, rfl⟩ := hz
        exact hfk b
    · rw [← hgen]
      apply Subfield.closure_le.2
      rintro z (hz | ⟨hzU, hzk⟩)
      · exact Subfield.subset_closure (Or.inl hz)
      · rw [hexp z hzU]
        refine Subfield.sum_mem _ fun b _ => ?_
        rw [Algebra.smul_def]
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inr (by simp)))
        exact Subfield.subset_closure (Or.inl ⟨C.vl (P b) z,
          value_mem_of_rationalPoint C _ (P b) (hSp (P b) (hP b).1).1 z hzk (hreg b z hzU), rfl⟩)
  · intro x hx i
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨b, rfl⟩ := hx
    exact hfi b i

end PadicSections.G.GeneratorsFromValues
