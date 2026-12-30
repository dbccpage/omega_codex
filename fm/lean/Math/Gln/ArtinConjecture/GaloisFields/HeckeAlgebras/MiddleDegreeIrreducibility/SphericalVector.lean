import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MiddleDegreeIrreducibility.DoubleCosetOperator
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CategoryTheory Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TensorFactorIrreducibility
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open ArtinGalois ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGaloisProofs.LocalLevelHeckeOperator

variable {B : Base} {D : Datum B} {c : Coef B}

theorem new_form (hSMO : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hm : ∀ τ, χ.m τ = 0) (hF : IsForm n χ φ) (hs : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) :
    ∃ φ' : RamanujanSelberg.G D.K D.N → ℂ, IsAlmostSphericalCuspForm φ' ∧ HasWt (basic D) φ' ∧ EvF n χ φ' f ∧
      ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ∃ a, RamanujanSelberg.Sat w φ' a := by
  have hN : 0 < D.N := B.fp.out.pos
  have hcu : IsAlmostSphericalCuspForm φ := ⟨hF.1, hs⟩
  obtain ⟨-, -, ψ, hψ, hcψ, hsat⟩ := hSMO D.K D.N φ hN hcu
  have e : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan ψ := by
    refine ArtinGaloisProofs.DescentsExistUnique.sp_eq hcu hcψ ?_
    filter_upwards [ArtinGaloisProofs.StrongMultiplicityOneSatake₂.sat_span hψ] with w h a a' ha ha'
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hcψ.1.ne (h a ha) ha'
  refine ⟨ψ, hcψ, ?_, ?_, fun w hw => ?_⟩
  · have hl : lamOf χ = basic D := by
      have : (lamOf χ).l = (basic D).l := by funext τ i; simp [lamOf, hm τ]
      revert this
      generalize lamOf χ = l1
      generalize basic D = l2
      intro h; cases l1; cases l2; cases h; rfl
    have hw := hF.2.2.1
    rw [hl] at hw
    intro w hwc τ
    have := hw w hwc τ
    simp only [ArtinGalois.Aut.HasComplexLocalParameter, e] at this
    exact this
  · refine ⟨hE.1, fun w i a h0 hi ha => hE.2 w i a h0 hi ?_⟩
    obtain ⟨x, hx, hx0, hxa⟩ := ha
    exact ⟨x, e ▸ hx, hx0, hxa⟩
  · obtain ⟨-, x, hx, hx0, a, ha⟩ := hF.2.2.2.1 w hw
    exact ⟨a, hsat w a ⟨x, hx, hx0, ha⟩⟩

theorem mem_localLevel_of_tamePlace {n cc : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (h1 : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1) {w : RamanujanSelberg.Pl D.K}
    (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ Ucg (D := D) w) :
    g ∈ UpLoc f cc w := by
  have hP : ¬ D.LiesAbovePlaceSet₂ D.P w := not_in_P_of_isPlaceOutsideP D hw
  have hR : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w := not_in_auxiliary_of_isPlaceOutsideP D hw
  refine ⟨⟨fun _ => hg, fun h => (hP h).elim, fun h => (hR h).elim, fun h => absurd ?_ h⟩, fun x hx => ?_⟩
  · obtain ⟨v, hv, hov⟩ := hw
    exact ⟨v, Or.inl (Or.inl hv.1), hov⟩
  · have hat : ∀ w', w' ≠ w → atW D w' x = 1 := hx.2
    have hW : normDetCharacter D x = normDetCharacter D 1 := by
      unfold normDetCharacter
      refine finprod_congr fun w' => finprod_congr fun hw' => ?_
      have hne : w' ≠ w := fun e => hP (e ▸ hw')
      rw [hat w' hne, map_one]
    have hL : logLowerBlockDet D n x = logLowerBlockDet D n 1 := by
      unfold logLowerBlockDet
      refine finprod_congr fun w' => finprod_congr fun hw' => ?_
      have hne : w' ≠ w := fun e => hR (e ▸ hw')
      rw [hat w' hne, map_one]
    rw [← h1]
    simp only [invNebentypusAtPoint, hW, hL]

end ArtinGaloisProofs.TensorFactorIrreducibility
