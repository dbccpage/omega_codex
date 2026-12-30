import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.Pairing
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic

noncomputable section

open Classical

namespace PadicSections.G.AdjointHomCalculus

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter PadicSections.G.HeightSwapNeg PadicSections.G.HeightPairingSymmetry PadicSections.G.Stability₂ PadicSections.G.HomClosureProperties

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable {p h h' h'' : ℕ} {T T' T'' : ThetaVarietyData K Ω}

theorem ad_symm (hFx : FxP) (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T} (H : IsHeightPairingAdjoint k u u') : IsHeightPairingAdjoint k u' u := by
  obtain ⟨hu, hu', H⟩ := H
  refine ⟨hu', hu, fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  have hv' := keep hFx hp hU hT' hT hu' τ y v' hy e1
  have hv := keep hFx hp hU hT hT' hu τ y' v hy' e2
  have A := H τ htr y' v' y v hy' hy e2 e1
  change HeightDifferencePairing k T' τ v y = HeightDifferencePairing k T τ y' v' at A
  change HeightDifferencePairing k T τ v' y' = HeightDifferencePairing k T' τ y v
  rw [heightPairing_symm hHt hp hU hT htr hv' hy', heightPairing_symm hHt hp hU hT' htr hy hv, A]

theorem ad_add (hFx : FxP) (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {u w : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {u' w' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T} (Hu : IsHeightPairingAdjoint k u u')
    (Hw : IsHeightPairingAdjoint k w w') : IsHeightPairingAdjoint k (u + w) (u' + w') := by
  obtain ⟨hu, hu', Hu⟩ := Hu
  obtain ⟨hw, hw', Hw⟩ := Hw
  refine ⟨add_mem_thetaHom (St_of_OK hT') hu hw, add_mem_thetaHom (St_of_OK hT) hu' hw',
    fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  obtain ⟨a1, ha1⟩ := QuotientAddGroup.mk_surjective (u (cl T y))
  obtain ⟨a2, ha2⟩ := QuotientAddGroup.mk_surjective (w (cl T y))
  obtain ⟨b1, hb1⟩ := QuotientAddGroup.mk_surjective (u' (cl T' y'))
  obtain ⟨b2, hb2⟩ := QuotientAddGroup.mk_surjective (w' (cl T' y'))
  have A1 := Hu τ htr y b1 y' a1 hy hy' ha1.symm hb1.symm
  have A2 := Hw τ htr y b2 y' a2 hy hy' ha2.symm hb2.symm
  have oa1 := keep hFx hp hU hT hT' hu τ y a1 hy ha1.symm
  have oa2 := keep hFx hp hU hT hT' hw τ y a2 hy ha2.symm
  have ob1 := keep hFx hp hU hT' hT hu' τ y' b1 hy' hb1.symm
  have ob2 := keep hFx hp hU hT' hT hw' τ y' b2 hy' hb2.symm
  have c1 : cl T' (a1 + a2) = cl T' v' := by
    rw [class_add, ← e1, AddMonoidHom.add_apply, ← ha1, ← ha2]
  have c2 : cl T (b1 + b2) = cl T v := by
    rw [class_add, ← e2, AddMonoidHom.add_apply, ← hb1, ← hb2]
  change HeightDifferencePairing k T' τ a1 y' = HeightDifferencePairing k T τ y b1 at A1
  change HeightDifferencePairing k T' τ a2 y' = HeightDifferencePairing k T τ y b2 at A2
  change HeightDifferencePairing k T' τ v' y' = HeightDifferencePairing k T τ y v
  rw [← heightPairing_congr_class_left hHt hp hU hT' htr (definedOverCurve_add hT' oa1 oa2) hy' c1,
    ← heightPairing_congr_class_right hHt hp hU hT htr hy (definedOverCurve_add hT ob1 ob2) c2,
    (heightPairing_add_left_and_add_right hHt hp hU hT' htr oa1 oa2 hy' hy').1, (heightPairing_add_left_and_add_right hHt hp hU hT htr hy hy ob1 ob2).2, A1, A2]

theorem ad_neg (hFx : FxP) (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T} (Hu : IsHeightPairingAdjoint k u u') :
    IsHeightPairingAdjoint k (-u) (-u') := by
  obtain ⟨hu, hu', Hu⟩ := Hu
  refine ⟨hm_neg (St_of_OK hT') hu, hm_neg (St_of_OK hT) hu',
    fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  obtain ⟨a1, ha1⟩ := QuotientAddGroup.mk_surjective (u (cl T y))
  obtain ⟨b1, hb1⟩ := QuotientAddGroup.mk_surjective (u' (cl T' y'))
  have A1 := Hu τ htr y b1 y' a1 hy hy' ha1.symm hb1.symm
  have oa1 := keep hFx hp hU hT hT' hu τ y a1 hy ha1.symm
  have ob1 := keep hFx hp hU hT' hT hu' τ y' b1 hy' hb1.symm
  have c1 : cl T' (-a1) = cl T' v' := by
    rw [← e1, AddMonoidHom.neg_apply, ← ha1]; rfl
  have c2 : cl T (-b1) = cl T v := by
    rw [← e2, AddMonoidHom.neg_apply, ← hb1]; rfl
  change HeightDifferencePairing k T' τ a1 y' = HeightDifferencePairing k T τ y b1 at A1
  change HeightDifferencePairing k T' τ v' y' = HeightDifferencePairing k T τ y v
  rw [← heightPairing_congr_class_left hHt hp hU hT' htr (definedOverCurve_neg hT' oa1) hy' c1, ← heightPairing_congr_class_right hHt hp hU hT htr hy (definedOverCurve_neg hT ob1) c2,
    heightPairing_neg_left hHt hp hU hT' htr oa1 hy', heightPairing_neg_right, A1]

theorem ad_comp (hFx : FxP) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') (hT'' : T''.IsThetaVariety p k h'') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} {u' : ThetaQuotientGroup T' →+ ThetaQuotientGroup T}
    {w : ThetaQuotientGroup T' →+ ThetaQuotientGroup T''} {w' : ThetaQuotientGroup T'' →+ ThetaQuotientGroup T'} (Hu : IsHeightPairingAdjoint k u u') (Hw : IsHeightPairingAdjoint k w w') :
    IsHeightPairingAdjoint k (w.comp u) (u'.comp w') := by
  obtain ⟨hu, hu', Hu⟩ := Hu
  obtain ⟨hw, hw', Hw⟩ := Hw
  refine ⟨comp_mem_thetaHom hu hw, comp_mem_thetaHom hw' hu', fun τ htr y v y'' v'' hy hy'' e1 e2 => ?_⟩
  obtain ⟨m', hm'⟩ := QuotientAddGroup.mk_surjective (u (cl T y))
  obtain ⟨m, hm⟩ := QuotientAddGroup.mk_surjective (w' (cl T'' y''))
  have om' := keep hFx hp hU hT hT' hu τ y m' hy hm'.symm
  have om := keep hFx hp hU hT'' hT' hw' τ y'' m hy'' hm.symm
  have f1 : w (cl T' m') = cl T'' v'' := by
    show w (QuotientAddGroup.mk m') = _; rw [hm']; exact e1
  have f2 : u' (cl T' m) = cl T v := by
    show u' (QuotientAddGroup.mk m) = _; rw [hm]; exact e2
  exact (Hw τ htr m' m y'' v'' om' hy'' f1 hm.symm).trans (Hu τ htr y v m m' hy om hm'.symm f2)

theorem ad_id (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) :
    IsHeightPairingAdjoint k (AddMonoidHom.id (ThetaQuotientGroup T)) (AddMonoidHom.id (ThetaQuotientGroup T)) := by
  refine ⟨id_mem_thetaHom (St_of_OK hT), id_mem_thetaHom (St_of_OK hT), fun τ htr y v y' v' hy hy' e1 e2 => ?_⟩
  change HeightDifferencePairing k T τ v' y' = HeightDifferencePairing k T τ y v
  rw [← heightPairing_congr_class_left hHt hp hU hT htr hy hy' e1]
  exact heightPairing_congr_class_right hHt hp hU hT htr hy hy' e2

end PadicSections.G.AdjointHomCalculus
