import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InfinitelyManyCentres.Forward
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GeneratingCurves.Lemmas

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem point_sub_point_mem_degree_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1) (V W : C.CurvePlace₂) : C.pnt V - C.pnt W ∈ B.DegreeZeroDivisors Ω C.F := by
  have hd : ∀ V : C.CurvePlace₂, B.HDiv.deg (C.pnt V) = 1 := by
    intro V
    rw [B.HDiv.deg, Cv.pnt, Finsupp.sum_single_index (by simp), hdeg1 V]
    simp
  show B.degHom Ω C.F (C.pnt V - C.pnt W) = 0
  rw [map_sub]
  show B.HDiv.deg (C.pnt V) - B.HDiv.deg (C.pnt W) = 0
  rw [hd, hd, sub_self]

theorem mapDomain_point_sub_point {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (V W : C.CurvePlace₂) : Finsupp.mapDomain rp (C.pnt V - C.pnt W) = C.pnt (rp V) - C.pnt (rp W) := by
  rw [Finsupp.mapDomain_sub, Cv.pnt, Cv.pnt, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

theorem rp_eq_of_gp_of_ct {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel)
    (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (hR : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) (P W : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) (hCt : PlaceSpecializesTo C (k0 K k Ω) s P W) : rp P = W := by
  have hJ := (placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC s u rd rp hs hR).1 P W
  have hG := ((genericValuesStatement_holds p K k Ω hp hU C hC (k0 K k Ω)).2 P).1.1 hP
  exact hJ.2 (fun f hf hfV => ⟨hG f hf, hCt f hf hfV⟩)

theorem fl_pnt_sub_inf_le_ptF (hRb : Rb) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModelWithThetaCharacteristic) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver (k0 K k Ω) P) : C.fl (C.pnt P - C.pnt C.inf) ≤ C.ptF (k0 K k Ω) P := by
  have h := PadicSections.G.JacobianGenerationLemma.jGl_of hRb p K k Ω hp hU C hC P hP
  let F : IntermediateField k Ω := (C.ptF (k0 K k Ω) P).toSubfield.toIntermediateField
    (fun c => IntermediateField.subset_adjoin K _ (Or.inl (PadicSections.G.PointFieldHomFixed.mem_k0 c)))
  have hle : IntermediateField.adjoin k (C.ptF (k0 K k Ω) P : Set Ω) ≤ F :=
    IntermediateField.adjoin_le_iff.2 (fun a ha => ha)
  intro a ha
  exact hle (h ha)

end PadicSections.G
