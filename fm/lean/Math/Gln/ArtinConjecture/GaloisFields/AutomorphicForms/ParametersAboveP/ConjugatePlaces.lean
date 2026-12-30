import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Anticyclotomic
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.WeilGroupImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.RestrictionInduction
set_option autoImplicit false
open NumberField Filter
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugatePlaceSatake
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem main : ArtinGalois.Fam.DescentLocalUnramified.ConjPar := by
  unfold ArtinGalois.Fam.DescentLocalUnramified.ConjPar
  intro _ _ _ _ _ hI _ _ _ _ B D A η hη _ _ _ χ hχ hb ar ε r hL w' P' _ hP' K1 _ hK w e U U' he hFC hRes hDual
  have cχ : IsAlmostSphericalCuspForm χ := ⟨hχ, hb.1⟩
  have hN := nz_L A
  obtain ⟨-, hcj, ⟨χd, cd, hdu⟩, -, hdp, hcp⟩ := hI.tw _ 1 χ cχ
  obtain ⟨χc, cc, hcc⟩ := hcj A.c0 hN.1
  have etr := eventually_satake_conjugate_dual A hη hI hb cc hcc hdu
  obtain ⟨Vd, hVd, hdual⟩ := (hdp χd cd hdu).2 ar ε r hL w' P' hP'
  have hVc : ArtinGalois.Aut.HasFiniteLocalParameter r w' χc Vd := local_parameter_of_eventually_satake cc.2 etr hVd
  obtain ⟨P0, hP0⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w'
  have l1 : Lies (A.c0 • P0) (hN.mv w') := hN.mv_lies hP0
  have l2 : Lies (A.c0 • A.c0 • P0) w' := by rw [c0_smul_smul]; exact hP0
  obtain ⟨P'', hP''⟩ := ((hI.smo _ 1 χ one_pos cχ).1 ar ε r hL (hN.mv w')).1
  obtain ⟨e0, V', he0, hcomp, hV', hres0⟩ :=
    (hcp A.c0 hN.res χc (fun _ => rfl) cc hcc).2 ar ε r hL (hN.mv w') w' (A.c0 • P0) P'' l1 l2 hP''
  have hiso := ((hI.smo _ 1 χc one_pos cc).1 ar ε r hL w').2.1 V' Vd hV' hVc
  refine ⟨hN.mv w', ArtinGaloisProofs.WeilDeligneProjectionFormula.comp e0 e, P'', ?_, ?_, fun P hP => hN.mv_lies hP, hP'', ?_⟩
  · rw [ArtinGaloisProofs.WeilDeligneProjectionFormula.comp_deg, he0, he]
  · intro x
    show e.f (e0.f _) = _
    rw [hcomp]
    have hs : hN.res (IntermediateField.inclusion (ArtinGalois.Fam.DescentLocalUnramified.hF0 D A) x) = IntermediateField.inclusion (ArtinGalois.Fam.DescentLocalUnramified.hF0 D A) x :=
      Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (ArtinGaloisProofs.DescentDualInvariance.c0_props A).1 x x.2)
    rw [hs]
    exact hFC x
  · refine res1_of fun g'' g hg => ?_
    obtain ⟨u, hu1, hu2⟩ := ArtinGaloisProofs.WeilDeligneProjectionFormula.lift_im (fun _ => rfl) (ArtinGalois.BrauerLocalParameter.imSurj_holds _ _ e) hg
    have d1 := mul_eq_one_of_isDual_rank_one hDual g''
    have r1 := res1 hRes hu1
    have d2 := mul_eq_one_of_isDual_rank_one hdual u
    have i1 := iso1 hiso u
    have r0 := res1 hres0 hu2
    rw [r1] at d1
    rw [← r0, ← i1]
    linear_combination (Vd.ρ u 0 0) * d1 - (U'.ρ g'' 0 0) * d2

end ArtinGaloisProofs.ConjugatePlaceSatake

theorem ArtinGalois.Fam.DescentLocalUnramified.conjPar_holds : ArtinGalois.Fam.DescentLocalUnramified.ConjPar := ArtinGaloisProofs.ConjugatePlaceSatake.main
