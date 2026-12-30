import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.ConjugateSums
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.RankOneClassFieldTheory
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CompatibilityOffP
open DworkFamily.St (Fld Qb Ql AbsGaloisRat Rep)
open LocalCorrespondence (lf)

theorem tame_src (hk3 : ArtinGalois.Fam.ArtinReciprocityTotallyComplex) (B : ArtinGalois.Fam.Base) (K : Fld) [NumberField K] [IsTotallyComplex K] (v : RamanujanSelberg.Pl K)
    (hv : (B.p : 𝓞 K) ∉ v.asIdeal) (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction}
    {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) :
    ∃ (Φ : (lf v).W) (t : (lf v).W → Ql B.p), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ a b, LocalCorrespondence.LF.deg a = 0 → LocalCorrespondence.LF.deg b = 0 → t (a * b) = t a + t b) ∧
      ContinuousOn t {a | LocalCorrespondence.LF.deg a = 0} ∧ ∃ a, LocalCorrespondence.LF.deg a = 0 ∧ t a ≠ 0 := by
  obtain ⟨χ, hχ, hB, -⟩ := (hk3 B K).1 (fun _ => 1) ⟨fun _ _ _ _ => by simp, continuousOn_const⟩
    ⟨1, one_pos, fun _ _ => by simp⟩
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨1, one_pos, χ, hχ⟩ hB.1 v
  obtain ⟨Φ, t, -, -, hΦ, h1, h2, h3, -⟩ := (hB.2.2.2 ar ε r hL v σ i hσ hi).1 hv
  exact ⟨Φ, t, hΦ, h1, h2, h3⟩

end ArtinGaloisProofs.CompatibilityOffP
