import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.MultiplierCriterion
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.FunctionsOfEachOrder
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem isSpannedByFunctionsOver_riemannRochSpace_of_nonneg (hCf : CurveWithFormSecondClause) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC0 : C.IsCurveModel) (L : IntermediateField K Ω) (E : C.Dv) (hE0 : 0 ≤ E)
    (hpts : ∀ V ∈ E.support, C.IsRationalPointOver L V) : IsSpannedByFunctionsOver C L (B.LSp E) := by
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC0
  have : IsAlgClosed Ω := hU.2.2.1
  have base := PadicSections.V.CBaseT_base Ω C.F hC0.1
  have hdeg : ∀ V : C.CurvePlace₂, V.deg = 1 := base.2.2.2.2.2.1
  have hrr : ∀ X : C.Dv, 2 * (C.g : ℤ) - 1 ≤ X.deg →
      (Module.finrank Ω (B.LSp X) : ℤ) = X.deg + 1 - C.g :=
    fun X hX => PadicSections.G.RiemannRochFunctionOrders.riemannRoch_finrank_eq_of_le_deg hC0.1 C.g hC0.2.1 X hX
  have hfin : ∀ X : C.Dv, FiniteDimensional Ω (B.LSp X) := fun X => (hC0.2.1.1 X).1
  set N : ℕ := (E.deg + 2 * C.g + 1).toNat with hNdef
  have hN : E.deg + 2 * C.g + 1 ≤ (N : ℤ) := Int.self_le_toNat _
  set P : C.Dv := C.nInf N with hPdef
  set A : C.Dv := P - E with hAdef
  have hdP : P.deg = N := by
    show (B.degHom Ω C.F) (C.nInf N) = N
    unfold Cv.nInf
    rw [map_zsmul]
    show (N : ℤ) • B.HDiv.deg (Finsupp.single C.inf (1 : ℤ) : C.Dv) = (N : ℤ)
    rw [PadicSections.G.RiemannRochSpaceMul.deg_single, hdeg]; simp
  have hPAE : P = A + E := by rw [hAdef, sub_add_cancel]
  have hdA : A.deg = N - E.deg := by
    have := PadicSections.G.RiemannRochSpaceMul.deg_add A E
    rw [← hPAE, hdP] at this; omega
  have hMeanInnerSubDegree : 2 * (C.g : ℤ) ≤ A.deg := by omega
  have hOvP : IsSpannedByFunctionsOver C L (B.LSp P) := isSpannedByFunctionsOver_riemannRochSpace_nInf p K k Ω hp hU C hC0 L N
  have hOvA : IsSpannedByFunctionsOver C L (B.LSp A) :=
    isSpannedByFunctionsOver_riemannRochSpace_of_le p K k Ω hp hU C hC0 hc L A P (sub_le_self _ hE0)
      (by rw [hAdef, sub_sub_cancel]; exact hpts) hOvP
  obtain ⟨G, hG⟩ := (Submodule.fg_iff_finiteDimensional _).2 (hfin A)
  have hS : ∀ g ∈ G, ∃ Tg : Finset C.F, ↑Tg ⊆ (B.LSp A : Set C.F) ∩ C.FunctionSubfieldOver L ∧
      g ∈ Submodule.span Ω (Tg : Set C.F) := by
    intro g hg
    have hgA : g ∈ B.LSp A := hG ▸ Submodule.subset_span hg
    rw [hOvA] at hgA
    exact Submodule.mem_span_finite_of_mem_span hgA
  choose Tg hTg using hS
  set T : Finset C.F := G.attach.biUnion fun g => Tg g.1 g.2 with hTdef
  have hTsub : ∀ h ∈ T, h ∈ B.LSp A ∧ h ∈ C.FunctionSubfieldOver L := by
    intro h hh
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hh
    exact (hTg g.1 g.2).1 hg
  have hWordSpanOfDegree : Submodule.span Ω (T : Set C.F) = B.LSp A := by
    apply le_antisymm
    · exact Submodule.span_le.2 fun h hh => (hTsub h hh).1
    · rw [← hG]
      refine Submodule.span_le.2 fun g hg => ?_
      refine Submodule.span_mono (fun x hx => ?_) (hTg g hg).2
      exact Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hx⟩
  obtain ⟨h₁, hh₁T, hh₁0⟩ : ∃ h₁ ∈ T, h₁ ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hbot : B.LSp A = ⊥ := by
      rw [← hWordSpanOfDegree]; exact Submodule.span_eq_bot.2 fun h hh => hall h hh
    have := hrr A (by omega)
    rw [hbot, finrank_bot] at this
    push_cast at this; omega
  set bL := Module.Basis.ofVectorSpace L Ω
  have hfP : ∀ f ∈ B.LSp E, ∀ h ∈ B.LSp A, f * h ∈ B.LSp P := by
    intro f hf h hh
    have := PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem hf hh
    rwa [add_comm, ← hPAE] at this
  have hkey := key_mem_riemannRoch_space_of_mul_mem hrr hdeg A E P hPAE hMeanInnerSubDegree (T : Set C.F) hWordSpanOfDegree
  apply le_antisymm
  · intro f hf
    have hu1 : f * h₁ ∈ Submodule.span Ω ((B.LSp P : Set C.F) ∩ C.FunctionSubfieldOver L) := by
      rw [← hOvP]; exact hfP f hf h₁ (hTsub h₁ hh₁T).1
    obtain ⟨I, u, hu, hu0, hfe⟩ := exists_sum_ofVectorSpace_smul_decomposition C L (B.LSp P) hu1
    have hfeq : f = ∑ β ∈ I, bL β • (u β / h₁) := by
      have : f = (f * h₁) / h₁ := by field_simp
      rw [this, hfe, Finset.sum_div]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_div_assoc]
    have hgE : ∀ β ∈ I, u β / h₁ ∈ B.LSp E := by
      intro β hβ
      refine hkey _ fun h hh => ?_
      have hT' := hTsub h hh
      have hu2 : f * h ∈ Submodule.span Ω ((B.LSp P : Set C.F) ∩ C.FunctionSubfieldOver L) := by
        rw [← hOvP]; exact hfP f hf h hT'.1
      obtain ⟨I', u', hu', hu0', hfe'⟩ := exists_sum_ofVectorSpace_smul_decomposition C L (B.LSp P) hu2
      set J := I ∪ I'
      have e1 : ∑ γ ∈ J, bL γ • u γ = f * h₁ := by
        rw [hfe]; symm
        exact Finset.sum_subset Finset.subset_union_left fun γ _ hγ => by rw [hu0 γ hγ, smul_zero]
      have e2 : ∑ γ ∈ J, bL γ • u' γ = f * h := by
        rw [hfe']; symm
        exact Finset.sum_subset Finset.subset_union_right fun γ _ hγ => by rw [hu0' γ hγ, smul_zero]
      have hz : ∑ γ ∈ J, bL γ • (u' γ * h₁ - u γ * h) = 0 := by
        have : ∑ γ ∈ J, bL γ • (u' γ * h₁ - u γ * h) =
            (∑ γ ∈ J, bL γ • u' γ) * h₁ - (∑ γ ∈ J, bL γ • u γ) * h := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [smul_sub, smul_mul_assoc, smul_mul_assoc]
        rw [this, e1, e2]; ring
      have hld := eq_zero_of_sum_basis_smul_eq_zero hCf p K k Ω hp hU C hC0 L J (fun γ => u' γ * h₁ - u γ * h)
        (fun γ _ => Subfield.sub_mem _ (Subfield.mul_mem _ (hu' γ).2 (hTsub h₁ hh₁T).2)
          (Subfield.mul_mem _ (hu γ).2 hT'.2)) hz β (Finset.mem_union_left _ hβ)
      have : u β / h₁ * h = u' β := by
        field_simp
        linear_combination -hld
      rw [this]; exact (hu' β).1
    rw [hfeq]
    refine Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hgE β hβ, ?_⟩)
    exact Subfield.div_mem _ (hu β).2 (hTsub h₁ hh₁T).2
  · exact Submodule.span_le.2 Set.inter_subset_left

end PadicSections.G.ThetaVarieties
