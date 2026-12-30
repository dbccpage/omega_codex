import Gln.ArtinConjecture.GaloisFields.Families.DescendedForm.SplitStepStatement
import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.PrimeDegreeStep
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.BlocksAtLimitPrime
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedDescent
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.ToralExactness
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.WeilDeligneDuals
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DescendedForm
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescendedFormExistence ArtinGalois.Fam.DescendedForm
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open LocalCorrespondence (lf)

theorem ov_of_ov_of_ov_tower {A K1 K2 : Fld} [NumberField A] [NumberField K1] [NumberField K2] (hA : A ≤ K1) (h : K1 ≤ K2)
    {w' : RamanujanSelberg.Pl K2} {w : RamanujanSelberg.Pl K1} {v : RamanujanSelberg.Pl A} (h1 : PlaceLiesAbove w' w) (h2 : PlaceLiesAbove w' v) : PlaceLiesAbove w v := by
  obtain ⟨Q, hQ, hQ2, hQ1⟩ := h1
  exact ⟨Q, hQ, hQ1, ArtinGaloisProofs.F13_zero.under_eq_of_over (hA.trans h) h2 Q hQ hQ2⟩

theorem exists_above {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) (w : RamanujanSelberg.Pl K1) :
    ∃ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w := by
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.F13_zero.lies_ex w
  obtain ⟨w', hw'⟩ := ArtinGaloisProofs.F13_zero.exists_place_under_of_le h w P hP hPw
  exact ⟨w', P, hP, hw', hPw⟩

variable {B : Base}

theorem gal_le {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem dec_p {D : Datum B} (A : F0 D) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h2 : K2 ≤ D.K) (w : RamanujanSelberg.Pl K1) (hw : (B.p : 𝓞 K1) ∈ w.asIdeal) :
    ∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2 := by
  intro P hP g hg
  have hF1 : D.F ≤ K1 := le_sup_right.trans h1
  have hs := A.spl P ⟨hP.1, (ArtinGaloisProofs.QuadraticDescentOffP.lies_p hP).1 hw⟩
  have := hs (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, gal_le hF1 (Subgroup.mem_inf.1 hg).2⟩)
  exact gal_le h2 (gal_le le_sup_left this)

theorem dec_q {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h2 : K2 ≤ D.K) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl K1) (hw : PlaceLiesAbove w (D.q i n)) :
    ∀ P : Ideal Zb, Lies P w → DecompositionGroupAt P ⊓ Gal K1 ≤ Gal K2 := by
  intro P hP g hg
  have hF1 : D.F ≤ K1 := le_sup_right.trans h1
  have hq := ArtinGaloisProofs.F13_zero.under_eq_of_over hF1 hw P hP.1 hP.2
  have hs := D.q_splitsCompletely i n P hP.1 hq
  have := hs (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, gal_le hF1 (Subgroup.mem_inf.1 hg).2⟩)
  exact gal_le h2 this

theorem ine {D : Datum B} (A : F0 D) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h2 : K2 ≤ D.K) : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K1 ≤ Gal K2 := by
  intro P hP g hg
  have hF1 : D.F ≤ K1 := le_sup_right.trans h1
  have := A.unr P hP (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, gal_le hF1 (Subgroup.mem_inf.1 hg).2⟩)
  exact gal_le h2 (gal_le le_sup_left this)

theorem unr_down (hI : AutomorphicInputs) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2) {l : ℕ}
    (hc : ArtinGalois.Data.CycExt l K1 K2) (hl : l.Prime) {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K1 n → ℂ} {Φ : RamanujanSelberg.G K2 n → ℂ}
    (hb : IsCuspidalBaseChange₃ φ Φ) (hur : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K1 ≤ Gal K2) (w : RamanujanSelberg.Pl K1)
    (hu : ∀ w' : RamanujanSelberg.Pl K2, PlaceLiesAbove w' w → UnrAt w' Φ) : UnrAt w φ := by
  obtain ⟨w', hw'⟩ := exists_above h w
  obtain ⟨P, hP, hP2, hP1⟩ := hw'
  obtain ⟨fd, gal, fr⟩ := ArtinGaloisProofs.F8T_tower.step_gal hc
  exact ArtinGaloisProofs.CyclicDescentUnramified.unr_step hI h hn hb.1 hb.2.1 ⟨fd, gal, by rw [fr]; exact hl⟩
    (ArtinGaloisProofs.QuadraticDescentOffP.weak_baseChange_of_baseChange h hn hb) hb.2.2.2.1 ⟨hP, hP1⟩ ⟨hP, hP2⟩ (fun P hP _ => hur P hP)
    (hu w' ⟨P, hP, hP2, hP1⟩)

end ArtinGaloisProofs.DescendedForm
