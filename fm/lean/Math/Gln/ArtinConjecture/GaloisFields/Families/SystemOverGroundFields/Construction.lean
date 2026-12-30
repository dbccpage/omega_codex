import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.TamePlaces
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoherentFamilySystem
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Loci FamilyThroughAnchor Axis Lies DatumLiesOver Off CanP WeightGroup Dg)
set_option genInjectivity false
set_option genSizeOf false
variable [CanP]

section
variable {B : Base} {Δ : FamilySystemData B} {D₀ : Datum B} {I : Type} (H : Hy B Δ) (sk : Sk Δ D₀ I)

abbrev GroundFieldSystem : FamilySystem B.p where
  I := I
  D := SystemSetting H sk
  m := mw H sk
  Kf := CoefficientRingIndex Δ
  cf := systemCoefficients H
  J := BasePointIndex sk
  X := SystemFamily H sk
  seed _ _ := none
  ρ := ρw H sk
  ax := systemAxis H sk
  le i' i := Nonempty (DatumLiesOver (sk.D i) (sk.D i'))
  sm h k := systemBaseChangeAlgHom H sk h k
  isBC h k j β := isSystemBaseChange H sk h k j β
  bc h k := bcw H sk h k
  eul := isEulerFactor H sk
  enl i _ _ h := systemEnlargement H sk i h

set_option maxHeartbeats 800000 in
theorem enlargement_algebraMap (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) (s : WeightAlgebra (systemCoefficients H k) (mw H sk i)) :
    (GroundFieldSystem H sk).enl i h (algebraMap _ _ s) =
      algebraMap (WeightAlgebra (systemCoefficients H k') (mw H sk i)) _ (MvPowerSeries.map (Subring.inclusion h) s) := by
  have a1 := (lw H sk i k ((GroundFieldSystem H sk).seed i k)).alg s
  have a2 := (systemEnlargement_spec H sk i h).1 (ew H sk i k s)
  have a3 := H.modelCoord H.F B k.1 k'.1 (systemCoefficients H k) (systemCoefficients H k') (hcle H h) h (WeightGroup (sk.D i) × Dg (sk.D i))
    (mw H sk i) (systemBasis H sk i).b (ew H sk i k) (ew H sk i k') (hkw H k) (hkw H k') (hew H sk i k) (hew H sk i k') s
  have a4 := (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).alg (MvPowerSeries.map (Subring.inclusion h) s)
  show (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT.symm (fw H sk i h ((lw H sk i k ((GroundFieldSystem H sk).seed i k)).eT (algebraMap _ _ s))) = _
  rw [a1]
  erw [a2]
  rw [← a3]
  erw [← a4]
  exact RingEquiv.symm_apply_apply _ _

theorem basePoint_comp_systemEnlargement (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) (x' : (𝓕w H sk i k').TT →+* DworkFamily.St.Ql B.p)
    (hx : (𝓕w H sk i k').LiesOverAnchor x') : (𝓕w H sk i k).LiesOverAnchor
      (((x'.comp (lw H sk i k' none).eT.toRingHom).comp (systemEnlargement H sk i h)).comp (lw H sk i k none).eT.symm.toRingHom) := by
  have := (systemEnlargement_spec H sk i h).2.2 x' hx
  convert this using 1
  ext t
  show x' ((lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT ((lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT.symm
    (fw H sk i h ((lw H sk i k ((GroundFieldSystem H sk).seed i k)).eT ((lw H sk i k ((GroundFieldSystem H sk).seed i k)).eT.symm t))))) = x' (fw H sk i h t)
  have h1 := (lw H sk i k ((GroundFieldSystem H sk).seed i k)).eT.apply_symm_apply t
  have h2 := (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT.apply_symm_apply (fw H sk i h t)
  erw [h1, h2]

theorem map_enlargement_heckePoly (i : I) {k k' : CoefficientRingIndex Δ} (h : (systemCoefficients H k).O ≤ (systemCoefficients H k').O) (w : Place B.p) (hw : w ∉ (SystemSetting H sk i).pR) :
    (((GroundFieldSystem H sk).Y i k).H w).map ((GroundFieldSystem H sk).enl i h) = ((GroundFieldSystem H sk).Y i k').H w := by
  obtain ⟨g, hg, v, w', rfl, hl, hoff⟩ := H.placeConjugateToSequenceLimit₂ H.S B Δ (sk.D i) (sk.A i) (SystemSetting H sk i) k.1 (seedLevel H sk i k) (sk.gr i)
    (fits_setting H sk i) w
  have hns := not_tame_and_mem_SR (fits_setting H sk i) (hsd sk i k).2.1 hw
  have hO : Off (sk.D i) w' := hoff.2 ⟨hw, hns⟩
  have hsm : ∀ kk : CoefficientRingIndex Δ, ((GroundFieldSystem H sk).Y i kk).H (g • Place.ofSeq B.p v) = ((GroundFieldSystem H sk).Y i kk).H (Place.ofSeq B.p v) := by
    intro kk
    have hnl : g • Place.ofSeq B.p v ∉ (SystemSetting H sk i).pR ∪ ((GroundFieldSystem H sk).Y i kk).lev := by
      rintro (h1 | h1)
      · exact hw h1
      · exact hns (((lw H sk i kk ((GroundFieldSystem H sk).seed i kk)).lev _).1 h1)
    have := ((GroundFieldSystem H sk).Y i kk).H_smul _ hnl g⁻¹ (inv_mem hg)
    rw [inv_smul_smul] at this
    exact this.symm
  rw [hsm k, hsm k']
  have e1 := (lw H sk i k ((GroundFieldSystem H sk).seed i k)).H v w' hl hO
  have e2 := (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).H v w' hl hO
  have e3 := (systemEnlargement_spec H sk i h).2.1 w' hO
  have e4 : (((GroundFieldSystem H sk).Y i k).H (Place.ofSeq B.p v)).map ((GroundFieldSystem H sk).enl i h) =
      (((((GroundFieldSystem H sk).Y i k).H (Place.ofSeq B.p v)).map (lw H sk i k ((GroundFieldSystem H sk).seed i k)).eT.toRingHom).map
        (fw H sk i h)).map (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT.symm.toRingHom := by
    erw [Polynomial.map_map, Polynomial.map_map]; rfl
  rw [e4, e1]
  have e5 := congrArg (Polynomial.map (lw H sk i k' ((GroundFieldSystem H sk).seed i k')).eT.symm.toRingHom) e3
  refine e5.trans ?_
  rw [show (𝓕w H sk i k').FamilyHeckePolynomial w' = _ from e2.symm, Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom,
    Polynomial.map_id]

def GroundFieldSystemRealisation : IsPadicFamilySystem Δ D₀ (GroundFieldSystem H sk) where
  toSk := sk
  fits := fits_setting H sk
  bas := systemBasis H sk
  c k := k.1
  big k := k.2
  exists_eq_of_big c' h := ⟨⟨c', h⟩, rfl⟩
  hk := hkw H
  e := ew H sk
  he := hew H sk
  𝔊 := 𝔊w H sk
  𝓕 := 𝓕w H sk
  a := aw H sk
  l₀ i k := lw H sk i k none
  lk i k j := ⟨levelOfBasePoint H sk j, lw H sk i k j⟩
  levelFamilyMap_seed i k := ⟨_, rfl⟩
  levelFamilyMap_exhaustive i k L := ⟨some ⟨(L.S, L.nn, L.φ), L, rfl, rfl, rfl⟩,
    (Classical.choose_spec (⟨L, rfl, rfl, rfl⟩ : ∃ L' : LevelFamily (sk.D i) k.1, L'.S = L.S ∧ L'.nn = L.nn ∧ L'.φ = L.φ)).1,
    (Classical.choose_spec (⟨L, rfl, rfl, rfl⟩ : ∃ L' : LevelFamily (sk.D i) k.1, L'.S = L.S ∧ L'.nn = L.nn ∧ L'.φ = L.φ)).2.1,
    (Classical.choose_spec (⟨L, rfl, rfl, rfl⟩ : ∃ L' : LevelFamily (sk.D i) k.1, L'.S = L.S ∧ L'.nn = L.nn ∧ L'.φ = L.φ)).2.2⟩
  rho i k := (ρw_spec H sk i k).1.rho
  ax i k := systemAxis_spec H sk i k
  L h := Classical.choice h
  le _ _ h := h
  sm h k s := systemStructureMap_spec H sk h k s
  isBC _ _ _ _ := Iff.rfl
  eul _ _ _ _ _ _ := Iff.rfl
  bc h k := by have := bcMap_systemBaseChangeHom H sk h k; rw [← (systemBaseChange_spec H sk h k).1] at this; exact this
  bcW h k := (systemBaseChange_spec H sk h k).2
  enl i k k' h := ⟨enlargement_algebraMap H sk i h, map_enlargement_heckePoly H sk i h, basePoint_comp_systemEnlargement H sk i h⟩
end
end ArtinGaloisProofs.CoherentFamilySystem
