import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.ToralDescent
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PartsStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Main
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Gal)
open ArtinGaloisProofs.F8T_tower

theorem ArtinGalois.Fam.FixedComponentDescentParts.pLoc_holds : ArtinGalois.Fam.FixedComponentDescentParts.DescentParameterTotallyRamified := by
  unfold ArtinGalois.Fam.FixedComponentDescentParts.DescentParameterTotallyRamified ForallCyclicExtensionSetting
  intro _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hS hS' hΩ hBCM _ hfk χ' x' φ' hA hAppr φ hφ hb w w' hp hov hin
    ar ε r hL V hV
  have hI : AutomorphicInputs := hH.2.1
  obtain ⟨k, hk⟩ := hfk
  have hpp : B.p.Prime := B.fp.out
  have hn : 0 < D.N := hpp.pos
  haveI : IsTotallyComplex D.K := by
    let _ : Algebra B.E D.K := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra B.E D.K
  obtain rfl : w = pu Y.cK.1 w' := eq_placeUnder_of_liesOver Y.cK.1 hov
  have hp' : (B.p : 𝓞 D'.K) ∉ w'.asIdeal := fun h => hp ((ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hov B.p).1 h)
  have hun : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ 0) w' := by
    rintro ⟨v, hv, hvw⟩
    rcases hv with hv | hv
    · exact hp' ((ArtinGaloisProofs.DescentLocalUnramified.natCast_mem_asIdeal_iff_of_over hvw B.p).2 ((hS'.2.1 v).1 hv))
    · simp [Datum.AuxiliaryPlaceSet₂] at hv
  obtain ⟨-, a0, ha0⟩ := ArtinGaloisProofs.DescentLocalUnramified.satAt_of_unr (hA.2.1.1.2.2.2.1 w' hun)
  have hφ' : IsAlmostSphericalCuspForm φ' := (cu_and_cu_of_baseChange hb).2
  have hf : 0 < f := hk ▸ pow_pos hpp.pos k
  have ht : PrimeDegreeTower D.K D'.K := ArtinGaloisProofs.TotallyRamifiedTowerDescent.tw_pow hpp k PrimeDegreeTower.refl (hk ▸ Y.cK)
  have hQ' : ArtinGaloisProofs.TotallyRamifiedTowerDescent.Q w' φ' D'.K le_rfl φ' := by
    refine ⟨?_, t3_refl hI.smo hn (ArtinGaloisProofs.TotallyRamifiedTowerDescent.baseChange_refl₂ hφ')⟩
    rw [(placeUnder_refl_and_residueDegree_refl w').1]
    exact hA.2.2.2.2.2 w'
  have hQ : ArtinGaloisProofs.TotallyRamifiedTowerDescent.Q w' φ' D.K Y.cK.1 φ :=
    ArtinGaloisProofs.TotallyRamifiedTowerDescent.descend hI hn hf Y.cK hin hφ' ⟨a0, ha0⟩ φ ht le_rfl φ' hb hQ'
  obtain ⟨U, hU, hj⟩ := ArtinGaloisProofs.TotallyRamifiedTowerDescent.struct hI hn hf Y.cK hin hφ' ⟨a0, ha0⟩ le_rfl Y.cK.1 hQ hL V hV
  refine ⟨U, hU, fun j => ?_⟩
  obtain ⟨θ, h1, h2⟩ := hj j
  exact ⟨⟨θ, h1⟩, h2⟩
