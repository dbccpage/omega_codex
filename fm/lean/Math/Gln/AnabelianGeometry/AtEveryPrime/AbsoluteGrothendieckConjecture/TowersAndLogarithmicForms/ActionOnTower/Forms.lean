import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Forms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Defs

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem e3_fd_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem om_formOfWeightFunction_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : T.IsFormOfHomomorphism V w (formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w) := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have he : ∃ g, T.IsFormOfHomomorphism V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [formOfWeightFunction₂AtEveryPrime, dif_pos he]; exact he.choose_spec

theorem formOfWeightFunction_eq_of_om_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (hg : T.IsFormOfHomomorphism V w g) :
    formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w = g := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  exact ((hOm X A T V hV).1 w hw).1.unique (om_formOfWeightFunction_atEveryPrime hGal hOm T hV hw) hg

theorem e3_res_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphismsAtEveryPrime A V) : w ∈ WeightOneHomomorphismsAtEveryPrime A V' ∧ formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V' w = formOfWeightFunction₂AtEveryPrime T.toPre0AtEveryPrime V w := by
  have := e3_fd_atEveryPrime hGal T.toPre0AtEveryPrime hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (om_formOfWeightFunction_atEveryPrime hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T hV' h.1 h.2⟩

theorem om_congr_of_eqOn_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsFormOfHomomorphism V w g ↔ T.IsFormOfHomomorphism V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem formOfWeightFunction_congr₂_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    formOfWeightFunction₂AtEveryPrime T V w = formOfWeightFunction₂AtEveryPrime T V w' := by
  have hh : T.IsFormOfHomomorphism V w = T.IsFormOfHomomorphism V w' := funext fun g => propext (om_congr_of_eqOn_atEveryPrime T h g)
  rw [formOfWeightFunction₂AtEveryPrime, formOfWeightFunction₂AtEveryPrime, hh]

def e3_S_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A V, ∃ w' ∈ WeightOneHomomorphismsAtEveryPrime A V, z = formRatio₂AtEveryPrime T V w w'}

theorem KY_eq_adjoin_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (hOm : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.CoverFunctionField V = IntermediateField.adjoin (Qb p) (e3_S_atEveryPrime T.toPre0AtEveryPrime V) := by
  unfold Pre0AtEveryPrime.CoverFunctionField
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [formRatio₂AtEveryPrime, formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T hV hw hg, formOfWeightFunction_eq_of_om_atEveryPrime hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, om_formOfWeightFunction_atEveryPrime hGal hOm T hV hw⟩, _, ⟨w', hw', om_formOfWeightFunction_atEveryPrime hGal hOm T hV hw'⟩, rfl⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.E3
