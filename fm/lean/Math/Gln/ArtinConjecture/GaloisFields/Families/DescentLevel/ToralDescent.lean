import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.TowerDescent
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOnePlaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.ExtensionComposition
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine DecompositionGroupAt)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent

variable {n : ℕ} {K K' : Fld} [NumberField K] [NumberField K']

theorem stepP (hI : AutomorphicInputs) (hn : 0 < n) {w' : RamanujanSelberg.Pl K'} (P : Ideal Zb) (hP : Lies P w')
    {A C : Fld} [NumberField A] [NumberField C] (hC : C ≤ K') {l : ℕ} (hl : l.Prime) (hs : ArtinGalois.Data.CycExt l A C)
    (hD : DecompositionGroupAt P ⊓ Gal A ≤ Gal C) {φA : RamanujanSelberg.G A n → ℂ} {φC : RamanujanSelberg.G C n → ℂ} (hb : IsCuspidalBaseChange₃ φA φC)
    (hT0 : Toral (pu hC w') φC) : Toral (pu (hs.1.trans hC) w') φA := by
  obtain ⟨cA, cC⟩ := cu_and_cu_of_baseChange hb
  obtain ⟨hfd, hgal, hdeg⟩ := step_gal hs
  have hW : letI := alg hs.1
      ArtinGalois.Aut.WeakBC (mkF hn φA hb.1) ⟨1, fun _ => mkF hn φC hb.2.1, fun _ => 0⟩ := by
    refine ⟨cA.2, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, mkF], ?_⟩
    filter_upwards [eventually_satake_pow_of_baseChange hs.1 hb] with w hw a ha
    exact ⟨fun _ => a.map (· ^ dg hs.1 w), fun _ => hw a ha, by simp [dg]⟩
  rw [← (pu_pu_and_dg_mul_dg hs.1 hC w').1]
  obtain ⟨e, he⟩ := exists_over_ext hs.1 (pu hC w')
  have hPC : Lies P (pu hC w') := under_lies hC hP
  have hPA : Lies P (pu hs.1 (pu hC w')) := under_lies hs.1 hPC
  haveI := hP.1
  have hd : e.deg = 1 := (ArtinGaloisProofs.F8f_blk.deg1 hs.1 P hPC.2 hPA.2 hD e he).1
  have key := hI.l3a A C hs.1 n hn φA φC hb.1 hb.2.1 hfd hgal (hdeg.symm ▸ hl) hW (pu hC w') e he
  have hT : IsToralAt (pu hs.1 (pu hC w')) φA := by
    refine key.1.2 ⟨hI.tor C n φC _ cC hT0, fun ar ε r hL V hV => ?_⟩
    obtain ⟨U, hU⟩ := hT0 ar ε r hL V hV
    refine ⟨U, hU, fun j => ?_⟩
    obtain ⟨Y, hY⟩ := ArtinGaloisProofs.LocalParameterResInd.res_ex (ArtinGaloisProofs.DescentAtP.extInv e hd) (U j)
    exact ⟨Y, ArtinGaloisProofs.DescentAtP.isRes_of_inv e hd hY⟩
  intro ar ε r hL V hV
  obtain ⟨U, hU, -⟩ := hT ar ε r hL V hV
  exact ⟨U, hU⟩

theorem descendP (hI : AutomorphicInputs) [IsTotallyComplex K] (hn : 0 < n) {w' : RamanujanSelberg.Pl K'} (P : Ideal Zb) (hP : Lies P w')
    (hD : DecompositionGroupAt P ⊓ Gal K ≤ Gal K') (φ : RamanujanSelberg.G K n → ℂ) {C : Fld} (ht : PrimeDegreeTower K C) :
    ∀ [NumberField C], ∀ (hC : C ≤ K') (φC : RamanujanSelberg.G C n → ℂ), IsCuspidalBaseChange₃ φ φC → Toral (pu hC w') φC →
      Toral (pu (ht.le.trans hC) w') φ := by
  induction ht with
  | refl =>
    intro _ hC φC hb hT
    obtain ⟨c1, c2⟩ := cu_and_cu_of_baseChange hb
    exact fun ar ε r hL V hV => hT ar ε r hL V (localParameter_of_sameSatakeAE (sameSatakeAE_of_baseChange hb) c2.2 hV)
  | @tail A C hA hs ih =>
    intro _ hC φC hb hT
    haveI := numberField_of hA.fd
    obtain ⟨l, hl, hcl⟩ := hs
    haveI := isTotallyComplex_of_le₉ hA.le
    obtain ⟨φ1, hb1, hb2⟩ := exists_baseChange_factorization hI.iso hI.js hl hA hcl hn hb
    have hD' : DecompositionGroupAt P ⊓ Gal A ≤ Gal C := fun g hg => gal_anti hC (hD ⟨hg.1, gal_anti hA.le hg.2⟩)
    exact ih (hcl.1.trans hC) φ1 hb1 (stepP hI hn P hP hC hl hcl hD' hb2 hT)

end ArtinGaloisProofs.CyclicDescentLevel
