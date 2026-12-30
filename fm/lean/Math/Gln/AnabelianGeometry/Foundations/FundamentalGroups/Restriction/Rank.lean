import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.FixedFields
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Surjectivity

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionRankProof

open B FrattiniFrame TowerRestriction

theorem rk_holds : AuxiliaryRankStatement := by
  intro k L A _ _ _ _ _ l S₀ S₁ _ hS f hf N
  have h := twT_mono₂ (k := k) (A := A) l hS
  have := twT_isGalois k L A l S₁
  have hf' : ∀ (σ : towerGaloisGroup₂ k L A l S₁) (y : twT k L A l S₀) (y' : twT k L A l S₁),
      (y' : A) = (y : A) → ((f σ y : twT k L A l S₀) : A) = ((σ y' : twT k L A l S₁) : A) :=
    fun σ y y' hy => hf σ y y' hy
  have hs := RestrictionSurjectivity.surj_of h f hf'
  let e := RestrictionFixedFieldEquiv.fixEquiv h f hf' hs N
  letI : Algebra k (IntermediateField.fixedField (N.comap f)) :=
    ((algebraMap L (IntermediateField.fixedField (N.comap f))).comp (algebraMap k L)).toAlgebra
  letI : Algebra k (IntermediateField.fixedField N) :=
    ((algebraMap L (IntermediateField.fixedField N)).comp (algebraMap k L)).toAlgebra
  exact card_pic0Tors_eq_of_ringEquiv (RingEquiv.refl k) e.toRingEquiv
    (fun c => e.commutes (algebraMap k L c)) (ringChar k)

end RestrictionRankProof
end G
end PadicSections

end
