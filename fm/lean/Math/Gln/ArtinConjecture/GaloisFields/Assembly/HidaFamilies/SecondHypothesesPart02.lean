import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondHypotheses
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.SecondHypotheses.c_121a_holds : ArtinGalois.Fam.SecondHypotheses.C_121a := by
  unfold ArtinGalois.Fam.SecondHypotheses.C_121a
  intro hj hc hl hax hs
  exact hj hc (hl hax) hs

theorem ArtinGalois.Fam.SecondHypotheses.c_eul_holds : ArtinGalois.Fam.SecondHypotheses.C_eul := by
  unfold ArtinGalois.Fam.SecondHypotheses.C_eul
  intro hj ht hl hb
  exact hj ht hl hb

theorem ArtinGalois.Fam.SecondHypotheses.fixedComponentDescentBothForms_holds : ArtinGalois.Fam.SecondHypotheses.FixedComponentDescentBothForms := by
  unfold ArtinGalois.Fam.SecondHypotheses.FixedComponentDescentBothForms
  intro hj hfix hmap hlev hQlev hold hOrd hBlk ht hBr hFrac hLoc hprod hQLoc hQU hQA hQUn hB
  have hMap : FixedComponentDescentParts.DescentBaseChangeMap := hmap (hlev hQlev (hold hOrd hBlk)) (ht hBr hFrac)
  have hPartsDef24 : FixedComponentDescentParts.PProd := hprod hQLoc hQU hQA hQUn
  exact ⟨hj hfix hMap hLoc hPartsDef24, hB hfix hMap hLoc hPartsDef24⟩
