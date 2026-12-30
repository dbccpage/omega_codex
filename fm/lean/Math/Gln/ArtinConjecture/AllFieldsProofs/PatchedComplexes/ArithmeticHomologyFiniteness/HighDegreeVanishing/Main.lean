import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Transfer
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.NeatSplitting
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Complexes.RankOfRetract
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem high_null_of {A : Set (Pos K)} (hA : A = ∅ ∨ A = .univ) (N s : ℕ) : ∃ b : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] S, IsLev p S →
    S.ncard ≤ s → ∀ V, IsMod S V → ∀ i < -(b : ℤ),
    ArtinAllFields.OperatorCalculus.RankAt (.id R) ((p : R) ^ b • 𝟙 ((chains X S (idRel N R S) A).obj V)) i 0 := by
  obtain ⟨c, hc⟩ := transfer X N s
  obtain ⟨e, he⟩ := chain_splitting_of_isNeatOff X N s
  refine ⟨c + e, fun R _ _ S lev hs V hV i hi => ?_⟩
  obtain ⟨U', hU', neat, u, hu, inc, tr, comp⟩ := hc R S lev hs hA V hV
  exact rankAt_retract inc tr u (p : R) hu (Nat.le_add_right c e) comp i (he R S lev hs hA V hV U' hU' neat i (by omega))

end ArtinAllFieldsProofs.NeatLevelResolution
