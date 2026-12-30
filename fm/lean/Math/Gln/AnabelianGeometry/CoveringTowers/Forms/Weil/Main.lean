import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Correspondence

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Weil

theorem germStep (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) (K : Type) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] : GermStep K p where
  congr _ _ := isWeilGerm_congr
  conj _ := isWeilGerm_conj
  sum _ _ _ := isWeilGerm_sum h14.1
  abelian _ _ _ e _ _ _ _ he := IsInduced.isWeilGerm_iff ⟨e, he⟩ h14.1

theorem reciprocityStep (h4 : IntegralRep.Main) (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) (K : Type) [Field K]
    [NumberField K] (p : ℕ) [Fact p.Prime] : ReciprocityStep K p where
  dense _ := dense_isFrobenius h4
  cyclotomic := (AnabelianReciprocityLaw.eventually_natCast_notMem K p).mono fun _ hv _ hσ =>
    AnabelianReciprocityLaw.Motives.cyclotomicCharacter_frobenius (.refl _) hv hσ
  galois ι _ π := exists_openRep ι π h4 h14
  automorphic ι H R hR := (exists_sum ι h4 (h14.2 (fieldOf H)).toCorrespondenceFinite
    ((isWeilGerm_character h14.1 R le_rfl).1 hR)).imp fun _ h => h.corresponds h4

end MainClauses.AnabelianReciprocity.Tower.Forms
