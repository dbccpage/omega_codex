import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstComposition
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.FamilyFirstComposition.j1_holds : ArtinGalois.Fam.FamilyFirstComposition.J1 := by
  unfold ArtinGalois.Fam.FamilyFirstComposition.J1
  intro hFamilyThroughAnchor hRec hNorm hDeg h80 h8tr h81 h82a hFrob h82b h82c h9lev h91 h92a h92b hrat hax2 hfam hval hae hloc
    h104 h101 hgal h103 hbase hstep h131
  intro _ up ins o
  have fake := hFamilyThroughAnchor up ins o.coefficientRingProperties₂ o.weightRingProperties₂
  have recognition := hRec up o.weightRingProperties₂ fake
  have f80 := h80 up o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake hNorm
  have ftr := h8tr up o.coefficientRingProperties₂ o.weightRingProperties₂ fake f80
  have f81 := h81 up o.coefficientRingProperties₂ o.weightRingProperties₂ fake f80 ftr
  have f82a := h82a up ins o.coefficientRingProperties₂ o.weightRingProperties₂ fake f80 f81
  have frob := hFrob up ins o.coefficientRingProperties₂ o.weightRingProperties₂ fake
  have f82b := h82b up ins o.coefficientRingProperties₂ o.weightRingProperties₂ fake
  have f82c := h82c up ins fake o.tower frob
  have obj76 := h9lev up o.weightRingProperties₂ fake recognition
  have f91 := h91 up ins o.weightRingProperties₂ fake recognition o.tower o.form o.heckeBaseChangeHom₂ obj76
  have familyChangeOfDatum₂ := h92a up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake hDeg obj76 f91
  have familyGermAtOrigin₂ := h92b up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake recognition obj76
  have rat := hrat ins o.desc o.dform
  have ax2 := hax2 up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake recognition o.f10_0 o.l8a o.desc o.dform
  have fam := hfam up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake o.f10_0 o.l7b o.l8a f91 o.desc o.dform ax2
  have val := hval ins.hecke o.coefficientRingProperties₂ o.weightRingProperties₂ o.f10_0
  have ae := hae o.coefficientRingProperties₂ o.f10_0 o.desc rat fam val
  have loc := hloc ins o.weightRingProperties₂ o.f10_0 o.desc o.dform
  have axisCharacterTheorem₂ := h104 o.weightRingProperties₂ o.f10_0 o.desc ae loc
  have f101 := h101 up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.dense fake recognition o.f10_0 axisCharacterTheorem₂ o.dform o.anc f82a f82b
  have gal := hgal ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.f10_0 o.f10_2
  have f103 := h103 up ins o.weightRingProperties₂ fake o.tower gal f101
  have base := hbase up ins o.weightRingProperties₂ fake recognition obj76 familyGermAtOrigin₂ f101 o.desc o.anc
  have step := hstep up ins o.coefficientRingProperties₂ o.weightRingProperties₂ o.tower o.heckeBaseChangeHom₂ o.desc o.dform o.f13_0
  have obj75 := h131 base step
  exact ⟨fake, recognition, f80, f81, f82a, f82b, f82c, obj76, f91, familyChangeOfDatum₂, familyGermAtOrigin₂, axisCharacterTheorem₂, f101, f103, obj75⟩

theorem ArtinGalois.Fam.FamilyFirstComposition.xFrob_holds : ArtinGalois.Fam.FamilyFirstComposition.GaloisSideFrobeniusConclusion := by
  unfold ArtinGalois.Fam.FamilyFirstComposition.GaloisSideFrobeniusConclusion
  intro hFamilyThroughAnchor hFrob _ up ins o s
  exact ⟨hFamilyThroughAnchor up ins o s, hFrob up ins o s (hFamilyThroughAnchor up ins o s)⟩
