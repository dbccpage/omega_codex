import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.Rationality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.FiniteDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.DimensionLowerBound

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.E3
open scoped IntermediateField

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_adjoin_eq_top_fixedField_of_degF_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hL : GaussPointLambdaExistsAtEveryPrime p) (hC : Cus_Cut_atEveryPrime p) (T : PreAtEveryPrime A)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] (hn : 3 ≤ X.n) (hF : T.Full) (hD : DegFAtEveryPrime T) :
    ∃ u : T.M ⊤, (Qb p)⟮u⟯ = ⊤ := by
  obtain ⟨la, hla⟩ := exists_unit_pw_canonicalCuspGenerator_atEveryPrime hG hL hC T hF (by omega)
  have := finiteDimensional_weightOneFormSubspace_atEveryPrime hG hO T hF
  have hrk := sub_one_le_finrank_weightOneFormSubspace_atEveryPrime hG hO T hF hC la hla ⟨0, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank (Qb p) (weightOneFormSubspaceAtEveryPrime hO T) = r + 1 := ⟨Module.finrank (Qb p) (weightOneFormSubspaceAtEveryPrime hO T) - 1, by omega⟩
  let b := (Module.finBasis (Qb p) (weightOneFormSubspaceAtEveryPrime hO T)).reindex (finCongr hr)
  let g : Fin (r + 1) → T.M ⊤ := fun j => (b j : T.M ⊤)
  have hli : LinearIndependent (Qb p) g :=
    b.linearIndependent.map' (weightOneFormSubspaceAtEveryPrime hO T).subtype (Submodule.ker_subtype _)
  have hmem : ∀ j, (g j : T.KK) ∈ T.Frm ⊤ := fun j => (b j).2
  have hsp : ∀ z ∈ T.Frm ⊤, z ∈ Submodule.span (Qb p) (Set.range fun j => (g j : T.KK)) := by
    intro z hz
    let L : weightOneFormSubspaceAtEveryPrime hO T →ₗ[Qb p] T.KK := (IsScalarTower.toAlgHom (Qb p) (T.M ⊤) T.KK).toLinearMap.comp
      (weightOneFormSubspaceAtEveryPrime hO T).subtype
    have hr' : (Set.range fun j => (g j : T.KK)) = L '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [hr', Submodule.span_image, b.span_eq]
    exact ⟨⟨⟨z, mem_fixedField_top_of_mem_frm_atEveryPrime hO T hz⟩, hz⟩, Submodule.mem_top, rfl⟩
  have hdeg := hD (r + 1) g hli hmem hsp
  obtain ⟨hfd, -, hle, heq⟩ := functionField_degreeBound_holds (Qb p) (T.M ⊤) r g _ (by omega) hli rfl
  have hpos : 0 < Module.finrank (IntermediateField.adjoin (Qb p) {z | ∃ i j : Fin (r + 1), z = g i / g j}) (T.M ⊤) :=
    Module.finrank_pos
  have h1 : Module.finrank (IntermediateField.adjoin (Qb p) {z | ∃ i j : Fin (r + 1), z = g i / g j}) (T.M ⊤) = 1 := by
    have : (X.n : ℤ) ≤ r + 2 := by omega
    have hpos' : (1 : ℤ) ≤ (Module.finrank (IntermediateField.adjoin (Qb p) {z | ∃ i j : Fin (r + 1), z = g i / g j}) (T.M ⊤) : ℤ) := by
      exact_mod_cast hpos
    have hr1 : (1 : ℤ) ≤ r := by omega
    have : ((Module.finrank (IntermediateField.adjoin (Qb p) {z | ∃ i j : Fin (r + 1), z = g i / g j}) (T.M ⊤) : ℕ) : ℤ) ≤ 1 := by
      nlinarith
    omega
  obtain ⟨u, hu⟩ := heq (by
    rw [h1]
    have : (X.n : ℤ) ≤ r + 2 := by omega
    rw [h1, Nat.cast_one] at hle
    push_cast
    omega)
  exact ⟨u, by rw [← hu]; exact eq_top_of_finrank_eq_one _ h1⟩

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
