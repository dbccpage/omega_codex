import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.FormStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.CharacterRestrictions
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedLimitPoints
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal IsFrob Zb Ine qN)

theorem eta_pow {B : Base} {D : Datum B} (A : F0 D) {K1 K2 : Fld} [NumberField K1] [NumberField K2]
    (hF : D.F ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (η : Gal K1 →* ℂˣ)
    (hη : ∀ g : Gal K1, g.1 ∈ Gal K2 → η g = 1) {P : Ideal Zb} (hP : P.IsMaximal) {f0 f2 : AbsGaloisRat}
    (hf0 : IsFrob K1 P f0) (hf2 : IsFrob K2 P f2) :
    ∃ d : ℕ, qN K2 P = qN K1 P ^ d ∧ η ⟨f0, hf0.1⟩ ^ d = 1 := by
  obtain ⟨-, e1, r1, -, htow, -⟩ := (RegularReciprocity.fFrob K1 inferInstance).1 P hP
  obtain ⟨-, e2, -, -, -⟩ := (RegularReciprocity.fFrob K2 inferInstance).1 P hP
  obtain ⟨⟨m, hm⟩, hI⟩ := htow K2 inferInstance h12
  have hd : RegularReciprocity.resDeg K2 P / RegularReciprocity.resDeg K1 P = m := by rw [hm, Nat.mul_div_cancel_left _ r1]
  have hin := hI f0 f2 hf0 hf2
  rw [hd] at hin
  refine ⟨m, by rw [e2, e1, hm, pow_mul], ?_⟩
  have hG1F : Gal K1 ≤ Gal D.F := IntermediateField.fixingSubgroup_antitone hF
  have hG21 : Gal K2 ≤ Gal K1 := IntermediateField.fixingSubgroup_antitone h12
  have hGK : Gal (D.K ⊔ A.Mt) ≤ Gal K2 :=
    (IntermediateField.fixingSubgroup_antitone le_sup_left).trans (IntermediateField.fixingSubgroup_antitone h2)
  have hx : f2⁻¹ * f0 ^ m ∈ Gal K2 := by
    refine hGK (A.unr P hP ⟨hin, ?_⟩)
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hG1F (hG21 hf2.1))) (Subgroup.pow_mem _ (hG1F hf0.1) _)
  have hpow : f0 ^ m ∈ Gal K2 := by
    have := mul_mem hf2.1 hx
    rwa [mul_inv_cancel_left] at this
  rw [← map_pow]
  exact hη _ (by simpa using hpow)

theorem not_in_below {B : Base} {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2]
    (hF : D.F ≤ K1) {Z : Set (RamanujanSelberg.Pl D.F)} {w' : RamanujanSelberg.Pl K2}
    (hw' : ¬ ∃ v ∈ Z, PlaceLiesAbove w' v) {P : Ideal Zb} (hP : Lies P w') {w : RamanujanSelberg.Pl K1} (hw : Lies P w) :
    ¬ ∃ v ∈ Z, PlaceLiesAbove w v := by
  rintro ⟨v, hv, hov⟩
  exact hw' ⟨v, hv, ArtinGaloisProofs.CyclicTowerPrimeRefinement.place_over_trans₃ hF hov ⟨P, hP.1, hP.2, hw.2⟩⟩

end ArtinGaloisProofs.TwistedLimitPoints
