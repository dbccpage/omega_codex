import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaValues.ThetaAsValue
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.FixedDivisorSupport
import Gln.AnabelianGeometry.Foundations.Curves.DeterminantSymmetry.Degrees
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaRestriction.ClosedFieldOfPoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem theta_add_eq_mul_value_with_degree (hJh : PlaceDivisorSeventhStatement) (hJL : JhL) (hCf : CurveWithFormSecondClause) (hGv : GenericValuesStatement) (hPv : PlaceDivisorSecondStatement) (hPc : GaloisActionFirstClause)
    {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω)
    (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hJd : C.IsJacobianData (k0 K k Ω) T Φ d e i) (E : IntermediateField K Ω) (hE : IsAlgClosedFiniteTrdeg E)
    (P : Fin C.g → C.CurvePlace₂) (j : Fin C.g) (hGp : C.IsGenericPointOver E (P j)) (hPt : ∀ i', i' ≠ j → C.IsRationalPointOver E (P i'))
    (X : T.M) (hX : (i X : C.Dv) = C.nInf (C.g : ℤ) - C.PlaceSumDivisor₂ P) (D : T.M) (hD : T.IsFixedOverSubfield E D) :
    ∃ hD' : C.F, hD' ∈ C.FunctionSubfieldOver E ∧ hD' ∈ (P j).1 ∧ Cv.IsLeadingCoeffRepresentative Φ d (C.κ + C.nInf (C.g : ℤ) - ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') + (i D : C.Dv)) hD' ∧ (C.κ + C.nInf (C.g : ℤ) - ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') + (i D : C.Dv)).deg = (C.g : ℤ) ∧
      T.ϑ (X + D) = ((Additive.toMul (e (i (X + D))) : Ωˣ) : Ω) * Cv.sg Φ (C.κ + C.nInf (C.g : ℤ) - ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') + (i D : C.Dv)) (P j) * C.vl (P j) hD' := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdeg1 : ∀ V : C.CurvePlace₂, V.deg = 1 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.2.2.1
  have hPvC := hPv p K k Ω hp hU C hC
  have mono : ∀ (M : IntermediateField K Ω) (V : C.CurvePlace₂), M ≤ E → C.IsRationalPointOver M V → C.IsRationalPointOver E V :=
    fun M V hME hV => (hPvC E V).2 fun f hf hfV => hME ((hPvC M V).1 hV f hf hfV)
  have hinf : C.IsRationalPointOver E C.inf := mono ⊥ C.inf bot_le hC.2.2.2.2.2.2.2.1
  have hκ : ∀ V ∈ C.κ.support, C.IsRationalPointOver E V := fun V hV => mono ⊥ V bot_le (hC.2.2.2.2.2.2.2.2.1 V hV)
  have dκ : B.degHom Ω C.F C.κ = (C.g : ℤ) - 1 := hC.2.2.2.2.2.2.2.2.2.1
  have hFxD : C.IsGaloisFixedDivisor E (i D : C.Dv) := by
    intro σ hσ
    rw [← hJd.2.2.2.2.2.1 σ D, hD σ hσ]
  have hDs : ∀ V ∈ (i D : C.Dv).support, C.IsRationalPointOver E V :=
    pt_of_mem_support_of_fx E (fun V => (hPc p K k Ω hp hU C hC E V hE).2)
      (fun V => (hPc p K k Ω hp hU C hC E V hE).1.1) _ hFxD
  have hSs : ∀ V ∈ (∑ i' ∈ Finset.univ.erase j, C.pnt (P i')).support, C.IsRationalPointOver E V := by
    intro V hV
    obtain ⟨i', hi', hV'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hV)
    exact forall_mem_support_divisor_single (C.IsRationalPointOver E) (P i') 1 (hPt i' (Finset.ne_of_mem_erase hi')) V hV'
  set Z := (C.κ + C.nInf (C.g : ℤ) - ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') + (i D : C.Dv)) with hZ
  have hZs : ∀ V ∈ Z.support, C.IsRationalPointOver E V :=
    forall_mem_support_divisor_add _ (forall_mem_support_divisor_sub _ (forall_mem_support_divisor_add _ hκ (supp_nInf _ hinf _)) hSs) hDs
  have hreg : ∀ f ∈ C.FunctionSubfieldOver E, f ∈ (P j).1 := fun f hf => ((hGv p K k Ω hp hU C hC E).2 (P j)).1.1 hGp f hf
  have hnpt : ¬ C.IsRationalPointOver E (P j) := GenericPointReduction.gen_not_pt E (P j) hreg
  have hZj : Z (P j) = 0 := by
    by_contra h0
    exact hnpt (hZs _ (Finsupp.mem_support_iff.2 h0))
  have hZdeg : Z.deg = (C.g : ℤ) := by
    change B.degHom Ω C.F Z = (C.g : ℤ)
    have hD0 : B.degHom Ω C.F (i D : C.Dv) = 0 := (i D).2
    have hS : B.degHom Ω C.F (∑ i' ∈ Finset.univ.erase j, C.pnt (P i')) = (C.g : ℤ) - 1 := by
      rw [map_sum]
      simp only [degHom_pnt hdeg1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hg : 1 ≤ C.g := hC.2.2.1
      push_cast [Nat.cast_sub hg]; ring
    rw [hZ, map_add, map_sub, map_add, dκ, degHom_nInf hdeg1, hS, hD0]; ring
  obtain ⟨h, hRr⟩ := (hJh p K k Ω hp hU C hC Φ d hJd.2.1).2.2 Z hZdeg
  have hhE : h ∈ C.FunctionSubfieldOver E := hJL p K k Ω hp hU C hC Φ d E Z h hJd.1 hJd.2.1 hE hZdeg hZs hRr
  have hhP := hreg h hhE
  refine ⟨h, hhE, hhP, hRr, hZdeg, ?_⟩
  have hθ := hJd.2.2.2.1 (X + D)
  have hsplit : C.PlaceSumDivisor₂ P = ∑ i' ∈ Finset.univ.erase j, C.pnt (P i') + C.pnt (P j) := by
    unfold Cv.PlaceSumDivisor₂ Cv.pnt
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hXD : C.κ + (i (X + D) : C.Dv) = Z - C.pnt (P j) := by
    have : (i (X + D) : C.Dv) = (i X : C.Dv) + (i D : C.Dv) := by rw [map_add]; rfl
    rw [this, hX, hsplit, hZ]; abel
  rw [hθ, hXD, hRr.2 (P j), hZj]
  have hcf := (hCf p K k Ω hp hU C hC (P j) (Φ.t (P j)) (Φ.ht (P j))).2.2.2 h hhP
  rw [← hcf, mul_assoc]

end PadicSections.G.Mv
