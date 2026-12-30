import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.PrimeDegreeStep
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.all false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine)
open LocalCorrespondence (lf)

theorem under_eq {A C : Fld} [NumberField A] [NumberField C] (h : A ≤ C) {P : Ideal Zb} {w : RamanujanSelberg.Pl C}
    (hP : P.under (𝓞 C) = w.asIdeal) : P.under (𝓞 A) = (ArtinGaloisProofs.F8T_tower.pu h w).asIdeal := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI := ArtinGaloisProofs.F8T_tower.towerZ h
  show P.under (𝓞 A) = w.asIdeal.under (𝓞 A)
  rw [← hP, Ideal.under_under]

theorem unr_chain (hI : AutomorphicInputs) {n : ℕ} {hn : 0 < n} {K : Fld} [NumberField K] {φ : RamanujanSelberg.G K n → ℂ} {K2 : Fld}
    [NumberField K2] {φ2 : RamanujanSelberg.G K2 n → ℂ} (hc : ArtinGaloisProofs.CyclicTowerPrimeRefinement.WChain n hn K φ K2 φ2) :
    ∀ (P : Ideal Zb) (w : RamanujanSelberg.Pl K) (w2 : RamanujanSelberg.Pl K2), Lies P w → Lies P w2 →
      (∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 K) = w.asIdeal → Ine P' ⊓ Gal K ≤ Gal K2) →
      ArtinGalois.Aut.Sph φ2 → UnrAt w2 φ2 → UnrAt w φ := by
  induction hc with
  | refl =>
    intro P w w2 hP hP2 _ _ hu
    obtain rfl : w2 = w := HeightOneSpectrum.ext (hP2.2.symm.trans hP.2)
    exact hu
  | @tail K1 K2 _ _ φ1 φ2 h h1 h2 hd hbc hc ih =>
    intro P w w2 hP hP2 hur hs hu
    have hK1 : K ≤ K1 := ArtinGaloisProofs.CyclicTowerPrimeRefinement.le_of_wChain hc
    have hP1 := ArtinGaloisProofs.F8T_tower.under_lies h hP2
    have hw1 : ∀ P' : Ideal Zb, P'.under (𝓞 K1) = (ArtinGaloisProofs.F8T_tower.pu h w2).asIdeal →
        P'.under (𝓞 K) = w.asIdeal := fun P' hP' => by
      rw [under_eq hK1 hP', ← under_eq hK1 hP1.2]
      exact hP.2
    have hur1 : ∀ P' : Ideal Zb, P'.IsMaximal → P'.under (𝓞 K1) = (ArtinGaloisProofs.F8T_tower.pu h w2).asIdeal →
        Ine P' ⊓ Gal K1 ≤ Gal K2 := fun P' hm hP' =>
      le_trans (inf_le_inf_left _ (IntermediateField.fixingSubgroup_antitone hK1)) (hur P' hm (hw1 P' hP'))
    have hu1 := unr_step hI h hn h1 h2 hd hbc hs hP1 hP2 hur1 hu
    refine ih P w _ hP hP1 (fun P' hm hP' => le_trans (hur P' hm hP')
      (IntermediateField.fixingSubgroup_antitone h)) hbc.1 hu1

end ArtinGaloisProofs.CyclicDescentUnramified
