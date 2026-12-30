import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SameBreaks.PotentiallyCrystalline
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SameBreaks.TwistedExteriorPower
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.WeilDeligneExistence
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.Uniqueness
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

namespace ArtinGaloisProofs.PotentiallyCrystallineBreaks
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem break_res (SR : ArtinGalois.Data.SlopesRes) (WW : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistWeilDeligne) {b κ : ℕ} (hκ : 0 < κ) {k K : Fld}
    {P : Ideal Zb} [fk : FiniteDimensional ℚ k] [fK : FiniteDimensional ℚ K] (le : k ≤ K)
    {j : Qb →+* Qp p} (h : Ind j P) {U : DworkFamily.St.Rep p (2 * b + 1)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U)
    (hs : ArtinGalois.BEnd.StepAt k P b κ U) (i : ℕ) :
    ArtinGalois.Data.Break (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j U) κ i ↔
      ArtinGalois.Data.Break (DworkFamily.St.localGaloisSubgroup j k P) (DworkFamily.St.pullbackToLocalGalois j U) κ i := by
  have le' : localGaloisComap j K P ≤ localGaloisComap j k P := Subgroup.comap_mono (loc_mono le)
  have oH' : IsOpen (localGaloisComap j K P : Set (Γ p)) := isOpen_localGaloisSubgroup h K
  constructor
  · rintro ⟨i0, i1, s, hs', z⟩
    obtain ⟨K2, l2, f2, c2⟩ := crys_above fk hU
    have := f2
    have le2 : localGaloisComap j K2 P ≤ localGaloisComap j k P := Subgroup.comap_mono (loc_mono l2)
    have stU : ∀ γ, HasHT (localGaloisComap j K2 P) (DworkFamily.St.pullbackToLocalGalois j U) γ (ArtinGalois.Data.stepWeights b κ) := fun γ =>
      (ht_res h l2 hU γ _).1 (hs j h γ)
    have cW := (WW p b κ i (localGaloisComap j K2 P) (DworkFamily.St.pullbackToLocalGalois j U) hκ i0 i1 (c2 j h) stU).1
    obtain ⟨r, hr⟩ := ArtinGalois.AutomorphyLiftingGlobalData.potCrystallineHasWeilDeligne_holds p _ (localGaloisComap j k P) (localGaloisComap j K2 P) _
      (isRepL_twistedExteriorPower κ i (ArtinGaloisProofs.ConnectingCharacterSums.isLocalRep_pullback₂ h hU.1)) le2 cW
    obtain ⟨s0, hs0⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p _ (localGaloisComap j k P) _).2.1 r 0 hr
    have hs1 := SR p _ (localGaloisComap j k P) (localGaloisComap j K P) _ s0 le' oH' hs0
    have e := (ArtinGalois.AutomorphyLiftingGlobalData.slopesUniq_holds p _ (localGaloisComap j K P) _).2.2.1 s s0 hs' hs1
    subst e
    exact ⟨i0, i1, s, hs0, z⟩
  · rintro ⟨i0, i1, s, hs', z⟩
    exact ⟨i0, i1, s, SR p _ (localGaloisComap j k P) (localGaloisComap j K P) _ s le' oH' hs', z⟩

theorem sameBreaks_up (SR : ArtinGalois.Data.SlopesRes) (WW : ArtinGalois.AutomorphyLiftingGlobalData.ExteriorTwistWeilDeligne) {b κ : ℕ} (hκ : 0 < κ) {k K : Fld}
    {P : Ideal Zb} [FiniteDimensional ℚ k] [FiniteDimensional ℚ K] (le : k ≤ K)
    {U U' : DworkFamily.St.Rep p (2 * b + 1)} (hU : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U) (hU' : ArtinGalois.Loc.IsPotentiallyCrystallineAt k P U')
    (hs : ArtinGalois.BEnd.StepAt k P b κ U) (hs' : ArtinGalois.BEnd.StepAt k P b κ U')
    (hsb : ArtinGalois.BEnd.SameBreaks k P κ U U') : ArtinGalois.BEnd.SameBreaks K P κ U U' := fun j h i =>
  (break_res SR WW hκ le h hU hs i).trans ((hsb j h i).trans (break_res SR WW hκ le h hU' hs' i).symm)

end
end ArtinGaloisProofs.PotentiallyCrystallineBreaks
