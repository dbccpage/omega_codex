import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.ClosedFieldOfPoints
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.NonvanishingDenominator

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaValueDescent

theorem desc (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hXt : PlaceDivisorEleventhStatement) (hJ8L : J8L) (hJp : RationalSpanStatement) (hGn : PlaceDivisorTowerClause)
    {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (f : T.M → Ω)
    (e : C.CurvePlace₂ → T.M) (hJ : C.IsJacobianData (k0 K k Ω) T Φ d η i) (hf : f ∈ T.Sec L n A)
    (he : ∀ V : C.CurvePlace₂, (i (e V) : C.Dv) = C.pnt C.inf - C.pnt V) (Y : T.M)
    (L' : IntermediateField K Ω) (hL' : IsAlgClosedFiniteTrdeg L') (hLL' : L ≤ L')
    (hYpt : ∀ W ∈ (i Y : C.Dv).support, C.IsRationalPointOver L' W) (hinf : C.IsRationalPointOver L' C.inf)
    (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L' P) (Bs : Fin n → T.M) (hBs : ∀ j, T.IsFixedOverSubfield L (Bs j))
    (hsum : ∑ j, Bs j = A) (hP0 : T.ThetaTranslateProduct Bs (Y + e P) ≠ 0) :
    ∃ φ ∈ C.FunctionSubfieldOver L', ∀ V : C.CurvePlace₂, T.ThetaTranslateProduct Bs (Y + e V) ≠ 0 →
      φ ∈ V.1 ∧ f (Y + e V) / T.ThetaTranslateProduct Bs (Y + e V) = C.vl V φ := by
  have hGvL := hGv p K k Ω hp hU C hC.1 L'
  have hgen : ∀ g ∈ C.FunctionSubfieldOver L', g ∈ P.1 := ((hGvL.2 P).1).1 hP
  have hRg := hf Bs hBs hsum
  have hPvM := hPv p K k Ω hp hU C hC.1
  have hLM : L' ≤ C.ptF L' P := fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx)
  have hup : ∀ W, C.IsRationalPointOver L' W → C.IsRationalPointOver (C.ptF L' P) W := fun W hW =>
    (hPvM _ W).2 fun g hg hgW => hLM ((hPvM L' W).1 hW g hg hgW)
  have hPM : C.IsRationalPointOver (C.ptF L' P) P := (hPvM _ P).2 fun g hg hgP =>
    placeValue_mem_ptF C L' P g (Subfield.subset_closure (Or.inl hg)) hgP
  have hiYP : ((i (Y + e P) : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv) = (i Y : C.Dv) + (C.pnt C.inf - C.pnt P) := by
    rw [map_add, AddSubgroup.coe_add, he P]
  have hsupp : ∀ W ∈ ((i (Y + e P) : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv).support, C.IsRationalPointOver (C.ptF L' P) W := by
    intro W hW
    rw [hiYP] at hW
    rcases Finset.mem_union.1 (Finsupp.support_add hW) with h1 | h1
    · exact hup W (hYpt W h1)
    · rcases Finset.mem_union.1 (Finsupp.support_sub h1) with h2 | h2
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h2)]; exact hup _ hinf
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h2)]; exact hPM
  have hflM : C.fl ((i (Y + e P) : ↥(B.DegreeZeroDivisors Ω C.F)) : C.Dv) ≤ C.ptF L' P :=
    (hJp p K k Ω hp hU C hC.1 _ _ hsupp).2.2 (i (Y + e P)).2
  have ha1 := (hRg.1 (Y + e P) hP0).1
  rw [hJ.2.2.2.2.2.2.1] at ha1
  have haM : f (Y + e P) / T.ThetaTranslateProduct Bs (Y + e P) ∈ C.ptF L' P := sup_le (hLL'.trans hLM) hflM ha1
  obtain ⟨φ, ⟨hφL, hφa⟩, -⟩ := ((hGvL.2 P).2.1 hP _ haM).1
  refine ⟨φ, hφL, fun V hV => ?_⟩
  have hk0 := baseFixedField_le_of_closed hU L' hL'
  obtain ⟨s, hs, hrpP⟩ := (hXt p K k Ω hp hU C hC.1 L' P hk0 hP).1 (ConstantValueCoefficient.sp1 Ω) V
    (fun c _ => ConstantValueCoefficient.trivialSpecialization_self c)
  have hsOv : s.IsSpecializationOver L' := fun c hc => hs c hc c (ConstantValueCoefficient.trivialSpecialization_self c)
  have hsk0 : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsOv c (hk0 hc)
  obtain ⟨u, rd, rp, hRj, hred⟩ := hJ.2.2.2.2.2.2.2 s hsk0
  have hrP := hrpP u rd rp hRj
  have h8 := (hJ8L p K k Ω hp hU C hC.1 s u rd rp hsk0 hRj).2.2 L' hL' hsOv
  have hfixrp : ∀ W, C.IsRationalPointOver L' W → rp W = W :=
    GenericPointReduction.rp_eq_self_of_pt (hGn p K k Ω hp hU C hC.1).2.1 L' (hPvM L') s hsOv rp h8
  have hredY : T.red s (Y + e P) = Y + e V := by
    apply i.injective; apply Subtype.ext
    rw [hred, hiYP, map_add, AddSubgroup.coe_add, he V, Finsupp.mapDomain_add, Finsupp.mapDomain_sub]
    rw [Finsupp.mapDomain_congr (g := id) (fun W hW => hfixrp W (hYpt W hW)), Finsupp.mapDomain_id]
    simp only [Cv.pnt, Finsupp.mapDomain_single, hrP, hfixrp _ hinf]
  have hto := hRg.2 s (Y + e P) (fun c hc => hsOv c (hLL' hc)) (by rw [hredY]; exact hV)
  simp only [hredY] at hto
  have hφP : φ ∈ P.1 := hgen φ hφL
  have hφrp : φ ∈ (rp P).1 := ((h8 φ hφL P).1).2 ⟨hφP, by rw [hφa]; exact hto.1⟩
  have hto2 := (h8 φ hφL P).2 hφrp
  rw [hφa, hrP] at hto2
  rw [hrP] at hφrp
  exact ⟨hφrp, ConstantValueCoefficient.to_fun hto hto2⟩

end ThetaValueDescent

end PadicSections.G.ThetaVarieties
