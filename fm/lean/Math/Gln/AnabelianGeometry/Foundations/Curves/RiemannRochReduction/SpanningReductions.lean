import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.LocalEquations
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochReduction.SubspaceAvoidance
import Gln.AnabelianGeometry.Foundations.Curves.CartierDescent.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.BasePointFree
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeZero
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.RiemannRochReductionParts

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def ReductionSpansRiemannRochSpace : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (E : IntermediateField K Ω) (D : C.Dv), C.IsSpannedOverSubfield E (B.LSp D) →
    2 * (C.g : ℤ) - 2 < B.HDiv.deg D →
    ∃ (r : ℕ) (h : Fin r → u), (∀ i, (h i : C.F) ∈ C.FunctionSubfieldOver E ∧ (h i : C.F) ∈ B.LSp D) ∧
      Submodule.span Ω (Set.range fun i => rd (h i)) = B.LSp (Finsupp.mapDomain rp D)

def LeastOrderLiftsFromReduction : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
    s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp →
  ∀ (D : C.Dv) (f : u) (y : C.CurvePlace₂), (f : C.F) ∈ B.LSp D →
    rd f ∉ B.LSp (Finsupp.mapDomain rp D - Finsupp.single y 1) →
    ∀ x : C.CurvePlace₂, rp x = y → ∀ τ : C.F, B.IsUnif x τ →
      x.1.valuation (f : C.F) = x.1.valuation τ ^ (-(D x))

theorem pick (hB : ReductionSpansRiemannRochSpace) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs : s.IsSpecializationOver (k0 K k Ω)) (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (E : IntermediateField K Ω) (hinf : Infinite (E ⊓ k0 K k Ω : IntermediateField K Ω))
    (T : Finset C.CurvePlace₂) (D : C.Dv) (hO : C.IsSpannedOverSubfield E (B.LSp D))
    (hdeg : 2 * (C.g : ℤ) - 1 < B.HDiv.deg D) :
    ∃ F : u, (F : C.F) ∈ C.FunctionSubfieldOver E ∧ (F : C.F) ∈ B.LSp D ∧ rd F ≠ 0 ∧
      ∀ y ∈ T, rd F ∉ B.LSp (Finsupp.mapDomain rp D - Finsupp.single y 1) := by
  have hF := hC.1
  have hg := hC.2.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨r, h, hh, hspan⟩ := hB p K k Ω hp hU C hC s u rd rp hs hR E D hO (by omega)
  have hdm : B.HDiv.deg (Finsupp.mapDomain rp D) = B.HDiv.deg D := deg_mapDomain_places hF rp D
  let H : Option T → Submodule Ω C.F := fun o =>
    o.elim ⊥ (fun y => B.LSp (Finsupp.mapDomain rp D - Finsupp.single (y : C.CurvePlace₂) 1))
  have hH : ∀ o, ∃ z ∈ Submodule.span Ω (Set.range fun i => rd (h i)), z ∉ H o := by
    intro o
    rw [hspan]
    cases o with
    | none =>
      obtain ⟨z, hz, hz'⟩ := exists_mem_riemannRochSpace_notMem_sub_single hF hg C.inf (D := Finsupp.mapDomain rp D)
        (by rw [hdm]; exact hdeg)
      refine ⟨z, hz, ?_⟩
      intro hz0
      rw [show z = 0 from (Submodule.mem_bot Ω).1 hz0] at hz'
      exact hz' (Submodule.zero_mem _)
    | some y =>
      obtain ⟨z, hz, hz'⟩ := exists_mem_riemannRochSpace_notMem_sub_single hF hg (y : C.CurvePlace₂) (D := Finsupp.mapDomain rp D)
        (by rw [hdm]; exact hdeg)
      exact ⟨z, hz, hz'⟩
  obtain ⟨c, hck, hcH⟩ := exists_coeffs_avoiding_subspaces (E ⊓ k0 K k Ω) (fun i => rd (h i)) H hH
  have hcw : ∀ j, ∃ hw : c j ∈ s.w, s.ρ ⟨c j, hw⟩ = c j := fun j =>
    hs (c j) (IntermediateField.mem_inf.1 (hck j)).2
  choose hw hρ using hcw
  have hcu : ∀ j, ∃ h' : algebraMap Ω C.F (c j) ∈ u,
      rd ⟨_, h'⟩ = algebraMap Ω C.F (s.ρ ⟨c j, hw j⟩) := fun j => hR.2.2.1 (c j) (hw j)
  choose hu hrd using hcu
  let F : u := ∑ j, (⟨algebraMap Ω C.F (c j), hu j⟩ : u) * h j
  have hFc : (F : C.F) = ∑ j, c j • (h j : C.F) := by
    simp only [F, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Algebra.smul_def]
  have hrdF : rd F = ∑ j, c j • rd (h j) := by
    simp only [F, map_sum, map_mul, hrd, hρ, Algebra.smul_def]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rw [hFc]
    refine Subfield.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨c j, (IntermediateField.mem_inf.1 (hck j)).1,
      rfl⟩)) (hh j).1
  · rw [hFc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hh j).2
  · intro h0
    apply hcH none
    rw [← hrdF, h0]
    exact Submodule.zero_mem _
  · intro y hy
    have := hcH (some ⟨y, hy⟩)
    rwa [← hrdF] at this

theorem riemannRochReduction_of_spans_of_lifts (hB : ReductionSpansRiemannRochSpace) (hFx : LeastOrderLiftsFromReduction) : LocalEquationAuxiliaryC := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s u rd rp hs hR E X hX T hinf
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (C.g : ℤ) + |B.HDiv.deg X| < N :=
    ⟨(2 * (C.g : ℤ) + |B.HDiv.deg X| + 1).toNat, by
      have := Int.self_le_toNat (2 * (C.g : ℤ) + |B.HDiv.deg X| + 1); omega⟩
  have hdInf : B.HDiv.deg (C.nInf (N : ℤ)) = N := by
    unfold Cv.nInf
    rw [Finsupp.smul_single_one]
    exact divisor_deg_single_of_isFunField hF C.inf _
  set D1 : C.Dv := -X + C.nInf (N : ℤ) with hD1
  set D0 : C.Dv := C.nInf (N : ℤ) with hD0
  have hdeg1 : 2 * (C.g : ℤ) - 1 < B.HDiv.deg D1 := by
    rw [hD1, PadicSections.G.RiemannRochInterpolation.deg_add, PadicSections.G.RiemannRochInterpolation.deg_neg, hdInf]
    have := le_abs_self (B.HDiv.deg X)
    omega
  have hdeg0 : 2 * (C.g : ℤ) - 1 < B.HDiv.deg D0 := by
    have h3 : B.HDiv.deg D0 = N := hdInf
    have := abs_nonneg (B.HDiv.deg X)
    omega
  have hO1 : C.IsSpannedOverSubfield E (B.LSp D1) := PadicSections.G.LogDerivInverseDivisor.gl_neg p K k Ω hp hU C hC E X hX _
  have hO0 : C.IsSpannedOverSubfield E (B.LSp D0) := by
    have h := hC.2.2.2.2.2.2.2.2.2.2 N
    change B.LSp (C.nInf (N : ℤ)) = _ at h
    unfold Cv.IsSpannedOverSubfield
    apply le_antisymm
    · conv_lhs => rw [h]
      refine Submodule.span_mono ?_
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx1, Subfield.subset_closure (Or.inl hx2)⟩
    · exact Submodule.span_le.2 Set.inter_subset_left
  obtain ⟨F1, hF1E, hF1L, hF1r, hF1T⟩ := pick hB p K k Ω hp hU C hC s u rd rp hs hR E hinf T D1 hO1 hdeg1
  obtain ⟨F0, hF0E, hF0L, hF0r, hF0T⟩ := pick hB p K k Ω hp hU C hC s u rd rp hs hR E hinf T D0 hO0 hdeg0
  have := hR.2.1
  have hu1 : IsUnit F1 := isUnit_of_map_unit rd F1 (isUnit_iff_ne_zero.2 hF1r)
  have hu0 : IsUnit F0 := isUnit_of_map_unit rd F0 (isUnit_iff_ne_zero.2 hF0r)
  have hv1 := (ValuationSubring.valuation_eq_one_iff u F1).1 hu1
  have hv0 := (ValuationSubring.valuation_eq_one_iff u F0).1 hu0
  refine ⟨(F1 : C.F) / (F0 : C.F), div_mem hF1E hF0E, ?_, ?_⟩
  · rw [map_div₀, hv1, hv0, div_one]
  · intro x hx τ hτ
    have e1 := hFx p K k Ω hp hU C hC s u rd rp hs hR D1 F1 (rp x) hF1L (hF1T _ hx) x rfl τ hτ
    have e0 := hFx p K k Ω hp hU C hC s u rd rp hs hR D0 F0 (rp x) hF0L (hF0T _ hx) x rfl τ hτ
    have hτ0 : x.1.valuation τ ≠ 0 := by
      simpa using PadicSections.G.UniformizerValuationBounds.unif_ne x hτ
    rw [map_div₀, e1, e0, ← zpow_sub₀ hτ0]
    congr 1
    simp only [hD1, hD0, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply]
    ring

end PadicSections.G.RiemannRochReductionParts
