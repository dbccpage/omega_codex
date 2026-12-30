import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeOperatorsLocalGlobal
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam ArtinGalois.ParahoricJacquetModule
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.selectedLineEigencharOfGlobal_holds : ArtinGalois.Fam.SelectedLineEigencharOfGlobal := by
  unfold ArtinGalois.Fam.SelectedLineEigencharOfGlobal ArtinGalois.Fam.SelectedLineEigencharacter
  intro hG hL B D c W0 hyp226 hNS n χ f φ hn hfin hF hE i w hov hR ar ε r hIsL e Φ U hOver hΦ hBl σ χq hLoc hGen hChi hq πU hπ
  obtain ⟨c0, hc0⟩ := hG B D c W0 hyp226 hNS n χ f φ hn hfin hF hE i w hov hR ar ε r hIsL e Φ U hOver hΦ hBl σ hLoc hGen hq πU hπ
  refine ⟨c0, fun cc hcc o => ?_⟩
  obtain ⟨χ', v', cp', cm', hχ', hv'S, hv'0, hev', hP, hM⟩ := hc0 cc hcc o
  intro Sel _ v hv hv0 cp cm hp0 hm0 hgp hgz hgm
  have hp2 : B.p ≠ 2 := by have := B.h7; omega
  obtain ⟨h1, h2⟩ := hL B.p hp2 B.iC ar ε r hIsL (lf w) B.b σ hGen hq (ar (lf w) Φ) Φ rfl χq χ' hChi hχ' v v' cp cm cp' cm'
    hv hv'S hv0 hv'0 ⟨hp0, hm0, hgp, hgz, hgm⟩ hev'
  refine ⟨fun j hj u hu => ?_, fun j hj u hu => ?_⟩
  · rw [h1 j hj]; exact hP j hj u hu
  · rw [h2 j hj]; exact hM j hj u hu
