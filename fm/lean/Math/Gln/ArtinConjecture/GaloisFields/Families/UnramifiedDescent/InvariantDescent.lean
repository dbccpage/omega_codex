import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.UnramifiedBaseForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentUnramified
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf)

theorem cyclic_descent_unramified : ArtinGalois.Fam.CyclicDescentUnramified.DescentUnramified := by
  unfold ArtinGalois.Fam.CyclicDescentUnramified.DescentUnramified ForallCyclicExtensionSetting
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ w hw hwP
  obtain ⟨hUp, hI, -, -, -, hAF, -, -, -, -, -, -, h101, -, -, -, -⟩ := hyp
  obtain ⟨k, rfl⟩ := hk
  have hT : ArtinGaloisProofs.CyclicTowerPrimeRefinement.IsPrimeDegreeGaloisTower D.K D'.K := primeTower_of_cyclic_prime_pow B.fp.out k Y.cK
  haveI : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK
  have hn : 0 < D.N := by show 0 < B.p; have := B.h7; omega
  obtain ⟨φ'', hc, hsame⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.chain_ex hI.iso hI.smo ArtinGalois.BEnd.strongMultiplicityOne_holds hI.llc hn hT hbcφ
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.CyclicTowerPrimeRefinement.lies_ex w
  obtain ⟨w', hP'⟩ := ArtinGaloisProofs.InvariantCyclicDescent.lies_ex (L := D'.K) 1 hP.1
  rw [one_smul] at hP'
  have hKK' : D.K ≤ D'.K := Y.cK.1
  have hwP' : ¬ D'.LiesAbovePlaceSet₂ D'.P w' := by
    rintro ⟨v', hv', P1, hP1m, hP1K, hP1F⟩
    obtain ⟨v, hv, P2, hP2m, hP2F', hP2F⟩ := (Y.L.hP v').1 hv'
    refine hwP ⟨v, hv, P1, hP1m, ?_, ?_⟩
    · rw [under_eq hKK' hP1K, ← under_eq hKK' hP'.2]
      exact hP.2
    · rw [under_eq Y.L.hF hP1F, ← under_eq Y.L.hF hP2F']
      exact hP2F
  have hU' := unr_anchor hUp hAF h101 𝓕' hs' hanc happ w' hwP'
  have hU'' : UnrAt w' φ'' := by
    obtain ⟨b, ψ, hψ, hψ0, hsat⟩ := hU'
    refine ⟨b, ψ, ?_, hψ0, hsat⟩
    rw [hsame.sp]
    exact hψ
  have hur : ∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 D.K) = w.asIdeal → Ine P' ⊓ Gal D.K ≤ Gal D'.K := by
    intro P' hm hu' g hg
    have h1 := hw P' ⟨hm, hu'⟩ ⟨hg.1, IntermediateField.fixingSubgroup_antitone D.hFK hg.2⟩
    show g ∈ D'.K.fixingSubgroup
    rw [Y.hK, IntermediateField.fixingSubgroup_sup]
    exact ⟨hg.2, h1⟩
  exact unr_chain hI hc P w w' hP hP' hur hsame.1 hU''

end ArtinGaloisProofs.CyclicDescentUnramified
