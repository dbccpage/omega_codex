import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PointsFromFamily
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.ClassFieldDescent
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.RationalEffectiveDivisor
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.IteratedPDivision
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.LocalStatement

noncomputable section

open Classical

namespace PadicSections.G.PointsFromFamily

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusPowerFamilies PadicSections.G.FamilyStatements

theorem fam_of (hFT : ExistsEffectiveDivisorFamily) (hFJ : CanonicalMultipleRationalOnForm) (hRP : PDivisionFieldPowerBound) (hJ5 : J5) (hAc : PlaceDivisorThirdStatement) (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement)
    (hGn : PlaceDivisorTowerClause) : Fam := by
  intro p k Ω _ _ _ hp hU C hC hg L hL hA F hF hFm
  have : Fact p.Prime := ⟨hp⟩
  haveI hk : CharP k p := hU.1
  haveI : IsSepClosed L := hL.1
  haveI hΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨c, 𝓔, hc, hcdeg, hcan, h𝓔, hE⟩ := hFT p k Ω hp hU C hC hg L hL hA F hF hFm
  have h2g : 2 * C.g - 2 ≠ 0 := by omega
  obtain ⟨a, n, hn, han⟩ := Nat.exists_eq_pow_mul_and_not_dvd h2g p hp.ne_one
  refine ⟨a * (C.g + 1), 𝓔, h𝓔, fun E hE' => ⟨(hE E hE').1, (hE E hE').2.1, (hE E hE').2.2.1⟩, ?_⟩
  intro E hE' i v hv
  obtain ⟨hE0, hEg, hEpt, hEdeg, hEℓ, n', hn', hn'E⟩ := hE E hE'
  have hUj := PadicSections.G.InfiniteUnionOfPoints.um_powerSubfield hp hU L hL (i + a * (C.g + 1))
  have hMd := hv.1
  have hvpt : C.IsRationalPointOver (k0 k k Ω) v := by
    have hinf : (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v).IsRationalPointOver
        ((k0 k k Ω).restrictScalars (Lpw p (i + a * (C.g + 1)) L)) v := by
      have h5 := (hPv p _ k Ω hp hUj _ hMd ⊥ v).1 hMd.2.2.2.2.2.2.2.1
      exact (hPv p _ k Ω hp hUj _ hMd _ v).2 fun f hf hfV =>
        (bot_le : (⊥ : IntermediateField (Lpw p (i + a * (C.g + 1)) L) Ω) ≤ _) (h5 f hf hfV)
    exact ((hv.2.1 (k0 k k Ω)).2.2.2 v).2.2.1 hinf
  have hvdeg : (C.pnt v).deg = 1 := by
    have h10 : (((C.g : ℤ) - 1) • C.pnt v).deg = (C.g : ℤ) - 1 := hMd.2.2.2.2.2.2.2.2.2.1
    have h11 : (((C.g : ℤ) - 1) • C.pnt v).deg = ((C.g : ℤ) - 1) * (C.pnt v).deg :=
      (B.degHom Ω C.F).map_zsmul _ _
    have e : ((C.g : ℤ) - 1) * (C.pnt v).deg = ((C.g : ℤ) - 1) * 1 := by rw [mul_one, ← h11, h10]
    exact mul_left_cancel₀ (by omega) e
  have hdegS : ∀ (z : ℤ) (D : C.Dv), (z • D).deg = z * D.deg := fun z D => (B.degHom Ω C.F).map_zsmul _ _
  have hdegSub : ∀ D D' : C.Dv, (D - D').deg = D.deg - D'.deg := fun D D' => (B.degHom Ω C.F).map_sub _ _
  have hXd : c - (C.g : ℤ) • C.pnt v ∈ B.DegreeZeroDivisors Ω C.F := by
    show (c - (C.g : ℤ) • C.pnt v).deg = 0
    rw [hdegSub, hdegS, hvdeg, hcdeg, mul_one, sub_self]
  have hxd : E - c ∈ B.DegreeZeroDivisors Ω C.F := by
    show (E - c).deg = 0
    rw [hdegSub, hEdeg, hcdeg, sub_self]
  have hXpt : ∀ V ∈ (c - (C.g : ℤ) • C.pnt v).support, C.IsRationalPointOver (k0 k k Ω) V := by
    intro V hV
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · exact hc V h
    · have h1 := Finsupp.support_smul h
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h1)]
      exact hvpt
  have hxpt : ∀ V ∈ (E - c).support, C.IsRationalPointOver (k0 k k Ω) V := by
    intro V hV
    rcases Finset.mem_union.1 (Finsupp.support_sub hV) with h | h
    · exact hEpt V h
    · exact hc V h
  have hXk := PadicSections.G.DivisorFieldConstantDescent.fl_dn_le_k0_of_fl_le C L _ (F (i + a * (C.g + 1))) v hv _ hXd
    (PadicSections.G.DivisorFieldConstantDescent.divisorFieldOfDefinition_le_of_rational_support hJ5 hAc hp hU C hC _ hXd hXpt)
  have hxk := PadicSections.G.DivisorFieldConstantDescent.fl_dn_le_k0_of_fl_le C L _ (F (i + a * (C.g + 1))) v hv _ hxd
    (PadicSections.G.DivisorFieldConstantDescent.divisorFieldOfDefinition_le_of_rational_support hJ5 hAc hp hU C hC _ hxd hxpt)
  have hxfl : (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v).fl (E - c) ≤
      PowerSubfieldExtension p L (i + a * (C.g + 1)) (i + a * (C.g + 1)) le_rfl := by
    obtain ⟨e, he⟩ := PadicSections.G.IteratedPDivision.rad_of_fg hp (PowerSubfieldExtension p L (i + a * (C.g + 1)) (i + a * (C.g + 1)) le_rfl) _
      (hJ5 p _ k Ω hp hUj _ hMd ⊥ (E - c) 0 hxd (B.DegreeZeroDivisors Ω C.F).zero_mem).1
      (fun z hz => PadicSections.G.IteratedPDivision.k0_rad L hL le_rfl z (hxk hz))
    refine PadicSections.G.DivisorFieldPrimeToPDescent.fl_le_of_not_dvd_of_pow_mem hJ5 hp hUj _ hMd hxd _ e n' he hn' ?_
    have hp0 := ((hJ5 p _ k Ω hp hUj _ hMd ⊥ 0 0 (B.DegreeZeroDivisors Ω C.F).zero_mem (B.DegreeZeroDivisors Ω C.F).zero_mem).2.1
      _ hn'E).2
    have e2 := congrArg (Cv.fl (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v)) (natCast_zsmul (E - c) n')
    exact (le_of_eq (e2.symm.trans hp0)).trans bot_le
  have hcast : (2 * (C.g : ℤ) - 2) = (((p ^ a * n : ℕ) : ℤ)) := by
    rw [← han]
    omega
  have hJ := hFJ p k Ω hp hU C hC hg L hL hA F hF hFm c hc hcdeg hcan (i + a * (C.g + 1)) v hv
  have e3 : (2 * (C.g : ℤ) - 2) • (c - (C.g : ℤ) • C.pnt v) = n • ((p ^ a : ℕ) • (c - (C.g : ℤ) • C.pnt v)) := by
    rw [hcast, natCast_zsmul, mul_comm, mul_smul]
  have hJ' := (le_of_eq (congrArg (Cv.fl (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v)) e3).symm).trans hJ
  have hYk : (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v).fl
      ((p ^ a : ℕ) • (c - (C.g : ℤ) • C.pnt v)) ≤ k0 (Lpw p (i + a * (C.g + 1)) L) k Ω := by
    refine le_trans ?_ hXk
    have := PadicSections.G.DivisorFieldPrimeToPDescent.divisorFieldOfDefinition_zsmul_le hJ5 hp hUj _ hMd hXd ((p ^ a : ℕ) : ℤ)
    rwa [natCast_zsmul] at this
  have hYd : (p ^ a : ℕ) • (c - (C.g : ℤ) • C.pnt v) ∈ B.DegreeZeroDivisors Ω C.F := (B.DegreeZeroDivisors Ω C.F).nsmul_mem hXd _
  have hY : (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v).fl
      ((p ^ a : ℕ) • (c - (C.g : ℤ) • C.pnt v)) ≤ PowerSubfieldExtension p L (i + a * (C.g + 1)) (i + a * (C.g + 1)) le_rfl := by
    obtain ⟨e, he⟩ := PadicSections.G.IteratedPDivision.rad_of_fg hp (PowerSubfieldExtension p L (i + a * (C.g + 1)) (i + a * (C.g + 1)) le_rfl) _
      (hJ5 p _ k Ω hp hUj _ hMd ⊥ _ 0 hYd (B.DegreeZeroDivisors Ω C.F).zero_mem).1
      (fun z hz => PadicSections.G.IteratedPDivision.k0_rad L hL le_rfl z (hYk hz))
    exact PadicSections.G.DivisorFieldPrimeToPDescent.fl_le_of_not_dvd_of_pow_mem hJ5 hp hUj _ hMd hYd _ e n he hn hJ'
  have hXfl := PadicSections.G.IteratedPDivision.fl_le_Eo_of_fl_pow_smul_le L hRP hJ5 hp hU hL hUj _ hMd a i le_rfl _ hXd hXk hY
  have hEeq : E - (C.g : ℤ) • C.pnt v = (c - (C.g : ℤ) • C.pnt v) + (E - c) := by abel
  refine PadicSections.G.RationalEffectiveDivisor.gl_of hRa hPv hGn hp hUj _ hMd _ E hE0 hEℓ ?_ ?_
  · show E - (C.g : ℤ) • C.pnt v ∈ B.DegreeZeroDivisors Ω C.F
    rw [hEeq]
    exact (B.DegreeZeroDivisors Ω C.F).add_mem hXd hxd
  · show (Cv.dn (Lpw p (i + a * (C.g + 1)) L) C (F (i + a * (C.g + 1))) v).fl (E - (C.g : ℤ) • C.pnt v) ≤ _
    rw [hEeq]
    refine (PadicSections.G.DivisorFieldPrimeToPDescent.divisorFieldOfDefinition_add_le hJ5 hp hUj _ hMd hXd hxd).trans (sup_le hXfl ?_)
    exact hxfl.trans (PadicSections.G.IteratedPDivision.powerIntermediateField_le_of_le p L _ _ (Nat.le_add_right _ _))

theorem pts_of (hDn : CurveFormAuxiliaryA) (hFT : ExistsEffectiveDivisorFamily) (hFJ : CanonicalMultipleRationalOnForm) (hRP : PDivisionFieldPowerBound) (hJ5 : J5) (hAc : PlaceDivisorThirdStatement) (hRa : PlaceDivisorFifthStatement)
    (hPv : PlaceDivisorSecondStatement) (hGn : PlaceDivisorTowerClause) (hAv : LocalEquationExistence₂) (hRd : LocalEquationAuxiliaryD) : PadicSections.G.RationalPointsOfForm.Pts :=
  PadicSections.G.InfiniteUnionOfPoints.pts_of hDn (fam_of hFT hFJ hRP hJ5 hAc hRa hPv hGn) (PadicSections.G.LocalStatement.loc_of hAv hRd hPv hGn)

end PadicSections.G.PointsFromFamily
