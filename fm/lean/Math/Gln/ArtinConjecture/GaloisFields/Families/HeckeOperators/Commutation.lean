import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.LevelZeroOperators
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.FiniteCohomology
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.DifferentPlacesCommute
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedOperatorsCommute
open DworkFamily.St (Ql)

theorem not_Rn0 {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) : ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ 0) w := by
  rintro ⟨v, hv, -⟩
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  simp at hv

theorem ne_good {B : Base} (D : Datum B) {n : ℕ} {u : RamanujanSelberg.Pl D.K} (hu : D.LiesAbovePlaceSet₂ D.P u) (w : PlaceOutsideLevel D n) : u ≠ w.1 := by
  rintro rfl
  obtain ⟨v, hv, hov⟩ := hu
  exact w.2 ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), hov⟩

theorem main : OpsComm0c := by
  unfold OpsComm0c
  intro B D c W0 C χ f0 πU _ _
  refine ⟨1, fun cc hcc o => ⟨?_, ArtinGaloisProofs.RationalComparisonGluing.finite_iota D 0, ArtinGaloisProofs.RationalComparisonGluing.finite_kap D 0, ?_, ?_⟩⟩
  · have := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds D c W0).2.1
    exact finite_level D 0 cc hcc D.β (LatticeScalarExtension W0 (c := c)) (twistedLevelRepAtPoint W0 f0 cc)
  · rintro ((a | a) | (⟨a, j⟩ | ⟨a, j⟩)) ((b | b) | (⟨b, k⟩ | ⟨b, k⟩)) <;>
      first
        | exact absurd a.2 (not_Rn0 D _)
        | exact absurd b.2 (not_Rn0 D _)
        | skip
    by_cases h : a = b
    · subst h
      exact Commute.refl _
    · exact end_comm D.β (exp_comm (fun e => h (Subtype.ext e)) (hasExpansionSupportedIn_of_isUpOperator hcc _ _ (o.hU a)) (hasExpansionSupportedIn_of_isUpOperator hcc _ _ (o.hU b)))
  · rintro w j ((a | a) | (⟨a, k⟩ | ⟨a, k⟩))
    · exact end_comm D.β (exp_comm (ne_good D a.2 w) (hasExpansionSupportedIn_of_isUpOperator hcc _ _ (o.hU a)) (top_expand hcc _ _ (o.hT w j)))
    all_goals exact absurd a.2 (not_Rn0 D _)

end ArtinGaloisProofs.TwistedOperatorsCommute

theorem ArtinGalois.Fam.opsComm0c_holds : ArtinGalois.Fam.OpsComm0c := by
  unfold ArtinGalois.Fam.OpsComm0c
  exact ArtinGaloisProofs.TwistedOperatorsCommute.main
