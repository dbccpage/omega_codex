import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalDivisors.ClassSubspace
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.PrincipalInvariance

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem rationalDivisors_subgroup_of_auxiliary (hRb : Rb) : PlaceDivisorFifthStatement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  set G := DivisorsDefinedOver hRb hp hU C hC L with hGdef
  have hinfP := infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hU C hC L
  have hsI : ∀ N : ℤ, ∀ V ∈ (C.nInf N).support, V = C.inf := by
    intro N V hV
    have := Finsupp.support_smul hV
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset this)
  have hpt : ∀ V : C.CurvePlace₂, C.IsRationalPointOver L V → C.pnt V ∈ G := by
    intro V hV N
    have hsupp : ∀ W ∈ (C.pnt V + C.nInf N).support, C.IsRationalPointOver L W := by
      intro W hW
      rcases Finset.mem_union.1 (Finsupp.support_add hW) with h | h
      · have : W = V := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
        rw [this]; exact hV
      · rw [hsI N W h]; exact hinfP
    exact (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L _ hsupp).1
  have hinfG : ∀ M : ℤ, C.nInf M ∈ G := by
    intro M
    have : C.nInf M = M • C.pnt C.inf := rfl
    rw [this]
    exact zsmul_mem (hpt C.inf hinfP) M
  have hbaseLeFunField : ∀ x ∈ C.RationalRiemannRochSpan L, x ∈ C.FunctionSubfieldOver L := by
    rintro x ⟨n, a, b, ha, hb, rfl⟩
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    have h1 : algebraMap Ω C.F (a i) ∈ C.FunctionSubfieldOver L := by
      show _ ∈ Subfield.closure _
      exact Subfield.subset_closure (Or.inr ⟨a i, ha i, rfl⟩)
    have h2 : b i ∈ C.FunctionSubfieldOver L := by
      show _ ∈ Subfield.closure _
      exact Subfield.subset_closure (Or.inl (hb i).1)
    exact mul_mem h1 h2
  refine ⟨G, fun D => Iff.rfl, hpt, fun X hX => ?_⟩
  have hE2 : C.fl X ≤ L → ∀ E : C.Dv, 0 ≤ E → E - C.nInf (C.rX X) - X ∈ B.Prin Ω C.F → E ∈ G := by
    intro hfl E hE0 hEp
    obtain ⟨f₀, hf0, hDf⟩ := hEp
    have hEe : X + C.nInf (C.rX X) + (E - C.nInf (C.rX X) - X) = E := by abel
    have hUX := UX_eq_riemannRochSpace C hC X hX _ f₀ hf0 hDf (by rw [hEe]; exact hE0)
    rw [hEe] at hUX
    have hsp := (curveWithFormSixthStatement_holds p K k Ω hp hU C hC L X hX).2.1 hfl
    rw [hUX] at hsp
    set A : C.Dv := C.nInf (3 * (C.g : ℤ)) - E with hA
    have hO : C.IsSpannedOverSubfield L (B.LSp A) := by
      unfold Cv.IsSpannedOverSubfield
      refine le_antisymm (hsp.le.trans (Submodule.span_mono ?_))
        (Submodule.span_le.2 Set.inter_subset_left)
      rintro x ⟨hx, hb⟩
      exact ⟨hx, hbaseLeFunField x hb⟩
    have hD0 := PadicSections.K.deg_principal_eq_zero Ω C.F hF _ ⟨f₀, hf0, hDf⟩
    have hX0 : X.deg = 0 := hX
    have hrg := (ell_add_nInf_rX_eq_one C hC X hX).2
    have hEdeg : E.deg = C.rX X := by
      rw [DivisorDegreeRank.divisor_deg_sub₁₀, DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF, hX0] at hD0
      omega
    have hMeanInnerSubDegree : 2 * (C.g : ℤ) ≤ A.deg := by
      rw [hA, DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF, hEdeg]; omega
    obtain ⟨n, h, hh, hbp⟩ := exists_basePointFree_family_over C hC L A hO hMeanInnerSubDegree
    intro N
    have hR := hRb p K k Ω hp hU C hC L (C.nInf (N + 3 * (C.g : ℤ))) A n h hh hbp
      (ovr_riemannRochSpace_nInf C hC L _)
    have e : C.nInf (N + 3 * (C.g : ℤ)) - A = E + C.nInf N := by
      rw [hA, ← nInf_sub C N (3 * (C.g : ℤ))]; abel
    rw [e] at hR
    exact hR
  refine ⟨⟨fun hfl => ?_, fun ⟨y, hy, hXyG⟩ => ?_⟩, hE2⟩
  · have hl1 := (ell_add_nInf_rX_eq_one C hC X hX).1
    have hne : B.LSp (X + C.nInf (C.rX X)) ≠ ⊥ := by
      intro h; unfold Cv.ℓ at hl1; rw [h, finrank_bot] at hl1; exact zero_ne_one hl1
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨Df, hDf⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 f hf0
    have hE0 := DivisorDegreeRank.add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hf hDf
    have hEG := hE2 hfl (Df + (X + C.nInf (C.rX X))) hE0
      (by
        have : Df + (X + C.nInf (C.rX X)) - C.nInf (C.rX X) - X = Df := by abel
        rw [this]; exact ⟨f, hf0, hDf⟩)
    refine ⟨Df, ⟨f, hf0, hDf⟩, ?_⟩
    have : X + Df = Df + (X + C.nInf (C.rX X)) - C.nInf (C.rX X) := by abel
    rw [this]
    exact sub_mem hEG (hinfG _)
  · have hfl := FieldOfClassZero.divisorClassField_add_principal C hy X
    rw [← hfl]
    refine fl_le_of_ovr hp hU C hC L (X + y) (hXyG _) ?_
    have hn : -(X + y) ∈ G := G.neg_mem hXyG
    have e : C.nInf (3 * (C.g : ℤ) - C.rX (X + y)) - (X + y) =
        -(X + y) + C.nInf (3 * (C.g : ℤ) - C.rX (X + y)) := by abel
    rw [e]
    exact hn _

end PadicSections.G.ThetaVarieties
