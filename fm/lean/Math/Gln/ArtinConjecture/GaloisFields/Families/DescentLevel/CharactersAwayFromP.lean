import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.ToralDescent
import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.UnramifiedBaseForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.UnramifiedCharacterSums
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.WeakOfBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent

theorem above {K K' : Fld} [NumberField K] [NumberField K'] (h : K ≤ K') (w : RamanujanSelberg.Pl K) :
    ∃ (P : Ideal Zb) (w' : RamanujanSelberg.Pl K'), Lies P w' ∧ pu h w' = w := by
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.lies_ex w
  obtain ⟨w', hP'⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := K') 1 hP.1
  rw [one_smul] at hP'
  exact ⟨P, w', hP', HeightOneSpectrum.ext ((under_lies h hP').2.symm.trans hP.2)⟩

theorem pow_gal' {f : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] (hc : ArtinGalois.Data.CycExt f K K') (g : Gal K) :
    (g ^ f).1 ∈ Gal K' := by
  let N : Subgroup (Gal K) := (Gal K').subgroupOf (Gal K)
  haveI : N.Normal := ⟨fun a ha b => by
    have h1 := gal_norm hc (b⁻¹).2 ha
    show b.1 * a.1 * b.1⁻¹ ∈ Gal K'
    simpa [mul_assoc] using h1⟩
  have hi : N.index = f := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  have := Subgroup.pow_index_mem N g
  rw [hi] at this
  exact this

theorem inertial_characters_away_from_p [CanP] (hUp : Up) (hI : AutomorphicInputs) (hAF : FamilyThroughAnchorTheorems) (h101 : FamilyAxisTheorem) {B : Base} {D D' : Datum B} {A : F0 D}
    {A' : F0 D'} {k : ℕ} (Y : Cyc A A' (B.p ^ k)) {c : Coef B} {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (𝓕' : FamilyThroughAnchor 𝔊' φ0') (hs' : Seed A' c φ0') {χ' : Arith D'} {x' : 𝓕'.TT →+* Ql B.p} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}
    (hanc : Anchor χ' φ') (happ : 𝓕'.Appr χ' x' fun _ => φ') {φ : RamanujanSelberg.G D.K D.N → ℂ} (hb : IsCuspidalBaseChange₃ φ φ')
    (w : RamanujanSelberg.Pl D.K) (hwP : ¬ D.LiesAbovePlaceSet₂ D.P w) :
    Toral w φ ∧ ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ U : Fin D.N → WD (lf w) 1,
      WD.IsSum U 0 V ∧ ∀ j, ∃ θ : Gal D.K →* ℂˣ, (∀ g : Gal D.K, g.1 ∈ Gal D'.K → θ g = 1) ∧
        ∀ (i : Qb →+* (lf w).Kb) u s, RegularReciprocity.St.Over w i → deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s → (U j).ρ u 0 0 = galoisCharacterValue θ s := by
  have hpp : B.p.Prime := B.fp.out
  have hn : 0 < D.N := hpp.pos
  haveI : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK
  have hf0 : 0 < B.p ^ k := pow_pos hpp.pos k
  have ht : PrimeDegreeTower D.K D'.K := ArtinGaloisProofs.TotallyRamifiedTowerDescent.tw_pow hpp k PrimeDegreeTower.refl Y.cK
  obtain ⟨P, w', hP', rfl⟩ := above Y.cK.1 w
  have hwP' : ¬ D'.LiesAbovePlaceSet₂ D'.P w' := by
    rintro ⟨v', hv', P1, hP1m, hP1K, hP1F⟩
    obtain ⟨v, hv, P2, hP2m, hP2F', hP2F⟩ := (Y.L.hP v').1 hv'
    refine hwP ⟨v, hv, P1, hP1m, ArtinGaloisProofs.CyclicDescentUnramified.under_eq Y.cK.1 hP1K, ?_⟩
    rw [ArtinGaloisProofs.CyclicDescentUnramified.under_eq Y.L.hF hP1F, ← ArtinGaloisProofs.CyclicDescentUnramified.under_eq Y.L.hF hP2F']
    exact hP2F
  have hu := ArtinGaloisProofs.CyclicDescentUnramified.unr_anchor hUp hAF h101 𝓕' hs' hanc happ w' hwP'
  have hφ' : IsAlmostSphericalCuspForm φ' := (cu_and_cu_of_baseChange hb).2
  have hQ' : Q w' φ' D'.K le_rfl φ' := ⟨by rw [(placeUnder_refl_and_residueDegree_refl w').1]; exact hanc.2.2.2.2.2 w',
    t3_refl hI.smo hn (baseChange_refl₂ hφ')⟩
  have hQ : Q w' φ' D.K Y.cK.1 φ := descendG hI hn hf0 Y.cK hφ' hu φ ht le_rfl φ' hb hQ'
  exact ⟨hQ.1, fun ar ε r hL V hV => structG hI hn hf0 Y.cK hφ' hu le_rfl Y.cK.1 hQ hL V hV⟩

end ArtinGaloisProofs.CyclicDescentLevel
