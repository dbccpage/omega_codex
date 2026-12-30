import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.SmallerDivisor

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_sum_ofVectorSpace_smul_decomposition {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (W : Submodule Ω C.F) {u : C.F}
    (hu : u ∈ Submodule.span Ω ((W : Set C.F) ∩ C.FunctionSubfieldOver L)) :
    ∃ (I : Finset (Module.Basis.ofVectorSpaceIndex L Ω)) (w : Module.Basis.ofVectorSpaceIndex L Ω → C.F),
      (∀ β, w β ∈ W ∧ w β ∈ C.FunctionSubfieldOver L) ∧ (∀ β, β ∉ I → w β = 0) ∧
        u = ∑ β ∈ I, Module.Basis.ofVectorSpace L Ω β • w β := by
  rw [Submodule.mem_span_set'] at hu
  obtain ⟨n, a, s, hs⟩ := hu
  set bL := Module.Basis.ofVectorSpace L Ω
  set I := Finset.univ.biUnion fun k => (bL.repr (a k)).support
  have ha : ∀ k, a k = ∑ β ∈ I, ((bL.repr (a k) β : L) : Ω) * bL β := by
    intro k
    conv_lhs => rw [← bL.linearCombination_repr (a k), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (show (bL.repr (a k)).support ⊆ I from fun β hβ =>
      Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hβ⟩)
      (fun β c => c • bL β) (fun β _ => zero_smul _ _)]
    rfl
  refine ⟨I, fun β => ∑ k, ((bL.repr (a k) β : L) : Ω) • (s k : C.F), fun β => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (s k).2.1
  · refine Subfield.sum_mem _ fun k _ => ?_
    rw [Algebra.smul_def]
    exact Subfield.mul_mem _ (C.algebraMap_mem_functionSubfieldOver L (bL.repr (a k) β).2) (s k).2.2
  · intro β hβ
    refine Finset.sum_eq_zero fun k _ => ?_
    have : bL.repr (a k) β = 0 := by
      by_contra h
      exact hβ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
    rw [this]; simp
  · rw [← hs]
    calc ∑ k, a k • (s k : C.F)
        = ∑ k, ∑ β ∈ I, (((bL.repr (a k) β : L) : Ω) * bL β) • (s k : C.F) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [ha k]
          rw [Finset.sum_smul]
      _ = ∑ β ∈ I, ∑ k, (((bL.repr (a k) β : L) : Ω) * bL β) • (s k : C.F) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          simp only [Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]

theorem eq_zero_of_sum_basis_smul_eq_zero (hCf : CurveWithFormSecondClause) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC0 : C.IsCurveModel) (L : IntermediateField K Ω)
    (J : Finset (Module.Basis.ofVectorSpaceIndex L Ω)) (x : Module.Basis.ofVectorSpaceIndex L Ω → C.F)
    (hx : ∀ β ∈ J, x β ∈ C.FunctionSubfieldOver L) (h0 : ∑ β ∈ J, Module.Basis.ofVectorSpace L Ω β • x β = 0) :
    ∀ β ∈ J, x β = 0 := by
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain hCf p K k Ω hp hU C hC0
  have hptL : C.IsRationalPointOver L C.inf := infinityRationalBaseChange_of_coefficients hCf p K k Ω hp hU C hC0 L
  obtain ⟨t, htL, htu⟩ := hptL.1
  set bL := Module.Basis.ofVectorSpace L Ω
  intro β hβ
  refine Cv.eq_zero_of_forall_laurentCoeff_eq_zero hc htu _ fun m => ?_
  have hm : ∀ γ ∈ J, C.cf C.inf t m (x γ) ∈ L := fun γ hγ =>
    expansionCoefficientsRational_holds p K k Ω hp hU C hC0 L C.inf t (x γ) m hptL htL htu (hx γ hγ)
  have hs : ∑ γ ∈ J.attach, (⟨_, hm γ.1 γ.2⟩ : L) • bL γ.1 = 0 := by
    have h1 := congrArg (C.cf C.inf t m) h0
    rw [Cv.laurentCoeff_sum_smul₂ hc htu, Cv.laurentCoeff_zero hc htu] at h1
    rw [← h1, ← Finset.sum_attach J]
    refine Finset.sum_congr rfl fun γ _ => ?_
    show C.cf C.inf t m (x γ.1) * bL γ.1 = bL γ.1 * C.cf C.inf t m (x γ.1)
    ring
  have hli := linearIndependent_iff'.1 (bL.linearIndependent.comp (fun γ : J => γ.1) Subtype.val_injective)
  have := hli J.attach (fun γ => (⟨_, hm γ.1 γ.2⟩ : L)) hs ⟨β, hβ⟩ (Finset.mem_attach _ _)
  exact congrArg Subtype.val this

end PadicSections.G.ThetaVarieties
