import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Defs

namespace AbsoluteGrothendieck.CrossedProductTowers.E3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem e3_fd (hGal : GaloisTheoryStatement p) (T : Pre0 A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    FiniteDimensional (RatFunc (Qb p)) (T.M V) := (hGal X A T V hV).1

theorem om_formOfWeightFunction (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) : T.IsFormOfHomomorphism V w (formOfWeightFunction₂ T.toPre0 V w) := by
  have := e3_fd hGal T.toPre0 hV
  have he : ∃ g, T.IsFormOfHomomorphism V w g := ((hOm X A T V hV).1 w hw).1.exists
  simp only [formOfWeightFunction₂, dif_pos he]; exact he.choose_spec

theorem formOfWeightFunction_eq_of_om (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms A V) {g : T.KK} (hg : T.IsFormOfHomomorphism V w g) :
    formOfWeightFunction₂ T.toPre0 V w = g := by
  have := e3_fd hGal T.toPre0 hV
  exact ((hOm X A T V hV).1 w hw).1.unique (om_formOfWeightFunction hGal hOm T hV hw) hg

theorem e3_res (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V V' : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hV' : IsOpen (V' : Set X.F)) (hle : V' ≤ V) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHomomorphisms A V) : w ∈ WeightOneHomomorphisms A V' ∧ formOfWeightFunction₂ T.toPre0 V' w = formOfWeightFunction₂ T.toPre0 V w := by
  have := e3_fd hGal T.toPre0 hV
  have h := (((hOm X A T V hV).1 w hw).2 _ (om_formOfWeightFunction hGal hOm T hV hw)).2.2.1 V' hV' hle
  exact ⟨h.1, formOfWeightFunction_eq_of_om hGal hOm T hV' h.1 h.2⟩

theorem om_congr_of_eqOn (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V)
    (g : T.KK) : T.IsFormOfHomomorphism V w g ↔ T.IsFormOfHomomorphism V w' g := by
  constructor
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).symm.trans (h2 v hv), h3⟩
  · rintro ⟨m, c, P, h1, h2, h3⟩; exact ⟨m, c, P, h1, fun v hv => (h hv).trans (h2 v hv), h3⟩

theorem formOfWeightFunction_congr₂ (T : Pre0 A) {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) :
    formOfWeightFunction₂ T V w = formOfWeightFunction₂ T V w' := by
  have hh : T.IsFormOfHomomorphism V w = T.IsFormOfHomomorphism V w' := funext fun g => propext (om_congr_of_eqOn T h g)
  rw [formOfWeightFunction₂, formOfWeightFunction₂, hh]

theorem mem_weightOneHomomorphisms_of_eqOn {V : Subgroup X.F} {w w' : X.F → ℂ_[p]} (h : Set.EqOn w w' V) (hw : w ∈ WeightOneHomomorphisms A V) :
    w' ∈ WeightOneHomomorphisms A V := by
  obtain ⟨h1, h2, U, hU, h3⟩ := hw
  refine ⟨h1.congr h.symm, fun v hv v' hv' => ?_, U, hU, fun u hu v hv => ?_⟩
  · rw [← h hv, ← h hv', ← h (V.mul_mem hv hv')]; exact h2 v hv v' hv'
  · obtain ⟨k1, k2⟩ := h3 u hu v hv
    exact ⟨k1, by rw [← h k1, ← h hv]; exact k2⟩

def e3_S (T : Pre0 A) (V : Subgroup X.F) : Set T.KK :=
  {z | ∃ w ∈ WeightOneHomomorphisms A V, ∃ w' ∈ WeightOneHomomorphisms A V, z = formRatio₂ T V w w'}

theorem KY_eq_adjoin (hGal : GaloisTheoryStatement p) (hOm : DifferentialOfCharacter p) (T : Pre A) {V : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) : T.CoverFunctionField V = IntermediateField.adjoin (Qb p) (e3_S T.toPre0 V) := by
  unfold Pre0.CoverFunctionField
  congr 1
  ext z
  constructor
  · rintro ⟨g, ⟨w, hw, hg⟩, g', ⟨w', hw', hg'⟩, rfl⟩
    exact ⟨w, hw, w', hw', by rw [formRatio₂, formOfWeightFunction_eq_of_om hGal hOm T hV hw hg, formOfWeightFunction_eq_of_om hGal hOm T hV hw' hg']⟩
  · rintro ⟨w, hw, w', hw', rfl⟩
    exact ⟨_, ⟨w, hw, om_formOfWeightFunction hGal hOm T hV hw⟩, _, ⟨w', hw', om_formOfWeightFunction hGal hOm T hV hw'⟩, rfl⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.E3
