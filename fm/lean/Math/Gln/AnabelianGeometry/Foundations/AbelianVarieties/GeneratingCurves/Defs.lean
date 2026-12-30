import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Product
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.JacobianGeneratingPoints

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

def JGf : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
    ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P →
      IsFunField k ↥(IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω))

def JGl : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
    ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P →
      (C.fl (C.pnt P - C.pnt C.inf) : Set Ω) ⊆ IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω)

def JGr : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
    ∀ P : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P → ∀ Q : C.CurvePlace₂, ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧
      ∀ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P = Q ∧ rp C.inf = C.inf

theorem generating_curves_of_parts (hf : JGf) (hl : JGl) (hr : JGr) : JacobianPointsPassToProducts := by
  refine ⟨?_, fun p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' r r' E E' z z' hG hG' =>
    PadicSections.G.ProductGeneratingPoints.prod_gc hT hT' E E' z z' hG hG'⟩
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C Φ d η i hMd hJ P hP z hz
  obtain ⟨-, -, -, -, hΛ, -, hfl, hred⟩ := hJ
  have hQ : ∀ Q : C.CurvePlace₂, ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧
      (i (T.red s z) : C.Dv) = C.pnt Q - C.pnt C.inf := by
    intro Q
    obtain ⟨s, hs, hsr⟩ := hr p K k Ω hp hU C hMd P hP Q
    obtain ⟨u, rd, rp, hRj, hrd⟩ := hred s hs
    obtain ⟨h1, h2⟩ := hsr u rd rp hRj
    refine ⟨s, hs, ?_⟩
    rw [hrd, hz, Finsupp.mapDomain_sub, Cv.pnt, Cv.pnt, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, h1, h2]
    rfl
  refine ⟨fun j => ?_, ?_⟩
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [Matrix.cons_val_zero]
    refine ⟨hf p K k Ω hp hU C hMd P hP, ?_, ?_⟩
    · rw [hfl z, hz]; exact hl p K k Ω hp hU C hMd P hP
    · obtain ⟨s, hs, hs'⟩ := hQ C.inf
      refine ⟨s, hs, (hΛ _).2 ?_⟩
      rw [hs', sub_self]; exact (B.Prin Ω C.F).zero_mem
  · have : IsAlgClosed Ω := hU.2.2.1
    have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hMd.1.1).2.2.2.2.2.1
    rw [eq_top_iff]
    intro X _
    apply AddSubgroup.mem_sup_left
    choose s hs hsQ using hQ
    set D : C.Dv := (i X : C.Dv) with hD
    have hdeg : ∑ V ∈ D.support, D V = 0 := by
      have h0 : HDiv.deg D = 0 := (i X).2
      rw [HDiv.deg, Finsupp.sum] at h0
      simpa [hdeg1] using h0
    have key : D = ∑ V ∈ D.support, D V • (C.pnt V - C.pnt C.inf) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hdeg, zero_smul, sub_zero]
      conv_lhs => rw [← Finsupp.sum_single D]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [Cv.pnt, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hX : X = ∑ V ∈ D.support, D V • T.red (s V) z := by
      apply i.injective
      apply Subtype.ext
      rw [map_sum, AddSubgroup.val_finsetSum]
      rw [hD] at key
      rw [key]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [map_zsmul, AddSubgroup.coe_zsmul, hsQ V]
    rw [hX]
    refine AddSubgroup.sum_mem _ fun V _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
    exact ⟨s V, 0, hs V, rfl⟩

end PadicSections.G.JacobianGeneratingPoints
