import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Clauses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.FiniteAvoidingFamily
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.RiemannRochSpace
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.PointAtInfinity
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem deg_multiple_infinity {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (C : Cv K Ω) (hF : B.IsFunField Ω C.F) (M : ℤ) : (C.nInf M).deg = M := by
  show B.degHom Ω C.F (M • Finsupp.single C.inf 1) = M
  rw [map_zsmul]
  show M • B.HDiv.deg (Finsupp.single C.inf (1 : ℤ) : B.HDiv Ω C.F) = M
  rw [DivisorDegreeRank.divisor_deg_single_eq_coeff hF, smul_eq_mul, mul_one]

theorem ovr_riemannRochSpace_nInf {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (M : ℤ) :
    C.IsSpannedOverSubfield L (B.LSp (C.nInf M)) := by
  unfold Cv.IsSpannedOverSubfield
  by_cases hM : 0 ≤ M
  · lift M to ℕ using hM
    have hsp := hC.2.2.2.2.2.2.2.2.2.2 M
    refine le_antisymm (hsp.le.trans (Submodule.span_mono ?_))
      (Submodule.span_le.2 Set.inter_subset_left)
    rintro x ⟨hx, h0⟩
    exact ⟨hx, Subfield.subset_closure (Or.inl h0)⟩
  · have hbot := DivisorDegreeRank.riemannRochSpace_eq_bot_of_deg_neg₂ hC.1 (D := C.nInf M) (by rw [deg_multiple_infinity C hC.1]; omega)
    rw [hbot]
    exact (eq_bot_iff.2 (Submodule.span_le.2 Set.inter_subset_left)).symm

theorem divisorClassFieldSeventhClause_of (hRa : PlaceDivisorFifthStatement) (hRb : Rb) : DivisorClassFieldSeventhClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC L X hX hpow
  haveI : IsAlgClosed Ω := hU.2.2.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := hU.1
  haveI : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hF : B.IsFunField Ω C.F := hC.1
  have hg : B.IsGenus Ω C.F C.g := hC.2.1
  obtain ⟨y₁, hy₁, E, r, hE, hEd, hr, hXy, hUX⟩ := supportRationality_riemannRochSpace_holds p K k Ω hp hU C hC X hX
  set A : C.Dv := C.nInf (3 * (C.g : ℤ)) - E with hAdef
  have hMeanInnerSubDegree : 2 * (C.g : ℤ) ≤ A.deg := by
    rw [hAdef, DivisorDegreeRank.divisor_deg_sub₁₀, deg_multiple_infinity C hF, hEd]
    omega
  have hsp := (curveWithFormSixthStatement_holds p K k Ω hp hU C hC (C.fl X) X hX).2.1 le_rfl
  rw [hUX] at hsp
  haveI : FiniteDimensional Ω (B.LSp A) := (hg.1 A).1
  obtain ⟨n, x, hxS, hxV⟩ := FiniteAvoidingFamily.fin_family (B.LSp A)
    ((B.LSp A : Set C.F) ∩ C.RationalRiemannRochSpan (C.fl X)) hsp.symm (fun V => B.LSp (A - C.pnt V))
    (fun V => DivisorClassFieldPart01.bpf hF hg hMeanInnerSubDegree V)
  set D₂ : C.Dv := p • A with hD₂
  have hFL : ∀ i, x i ^ p ∈ C.FunctionSubfieldOver L := by
    intro i
    obtain ⟨m, a, b, ha, hb, hx⟩ := (hxS i).2
    rw [hx, sum_pow_char]
    refine sum_mem fun j _ => ?_
    rw [smul_pow, Algebra.smul_def]
    have h1 : algebraMap Ω C.F (a j ^ p) ∈ C.FunctionSubfieldOver L := by
      show _ ∈ Subfield.closure _
      exact Subfield.subset_closure (Or.inr ⟨a j ^ p, hpow _ (ha j), rfl⟩)
    have h2 : b j ∈ C.FunctionSubfieldOver L := by
      show _ ∈ Subfield.closure _
      exact Subfield.subset_closure (Or.inl (hb j).1)
    exact mul_mem h1 (pow_mem h2 p)
  have hD2 : ∀ i, x i ^ p ∈ B.LSp D₂ := fun i =>
    RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 (DivisorClassFieldPart01.inL_pow (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 (hxS i).1) p)
  have hbp : ∀ V : C.CurvePlace₂, ∃ i, x i ^ p ∉ B.LSp (D₂ - C.pnt V) := by
    intro V
    obtain ⟨i, hi⟩ := hxV V
    refine ⟨i, fun hin => ?_⟩
    exact DivisorClassFieldPart01.pow_not_mem (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 (hxS i).1)
      (fun h => hi (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.2 h)) p (RiemannRochSpaceMembership₂.mem_riemannRochSpace_iff_inL₅.1 hin)
  obtain ⟨G, hGmem, hGpt, hGX⟩ := hRa p K k Ω hp hU C hC L
  have hEG : p • E ∈ G := by
    refine (hGmem _).2 fun N => ?_
    have hR := hRb p K k Ω hp hU C hC L (C.nInf ((p : ℤ) * (3 * (C.g : ℤ)) + N)) D₂ n
      (fun i => x i ^ p) (fun i => ⟨hFL i, hD2 i⟩) hbp (ovr_riemannRochSpace_nInf C hC L _)
    have e : C.nInf ((p : ℤ) * (3 * (C.g : ℤ)) + N) - D₂ = p • E + C.nInf N := by
      rw [hD₂, hAdef, smul_sub]
      simp only [Cv.nInf, add_smul, mul_smul, natCast_zsmul]
      abel
    rw [e] at hR
    exact hR
  have hinfG : C.nInf r ∈ G := by
    have h1 := hGpt C.inf (infinityRationalBaseChange_of_coefficients laurentExpansion_Cf_holds p K k Ω hp hU C hC L)
    have : C.nInf r = (r : ℤ) • C.pnt C.inf := rfl
    rw [this]
    exact zsmul_mem h1 _
  have hpX : p • X + p • y₁ ∈ G := by
    rw [← smul_add, hXy, smul_sub]
    exact sub_mem hEG (nsmul_mem hinfG p)
  exact ((hGX (p • X) (nsmul_mem hX p)).1).2 ⟨p • y₁, nsmul_mem hy₁ p, hpX⟩

end PadicSections.G.ThetaVarieties
