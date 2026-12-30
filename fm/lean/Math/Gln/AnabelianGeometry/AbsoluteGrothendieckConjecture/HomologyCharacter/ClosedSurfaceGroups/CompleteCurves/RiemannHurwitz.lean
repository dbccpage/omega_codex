import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.RiemannHurwitz
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PlaceFibres

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem riemannHurwitzFormula_of_galoisTheory₂ (hG : GaloisTheoryStatement p) : RiemannHurwitzFormula p := by
  intro X A T V _ _ hV
  classical
  have := finiteDimensional_towerFixedField_over_top T.toPre0 V
  have hdeg : Module.finrank (T.M ⊤) (T.M V) = (T.D ⊓ V).relIndex T.D := by
    have h1 := (hG X A T.toPre0 ⊤ isOpen_univ).2.2.2.1 V hV le_top
    rw [inf_top_eq, ← Module.finrank_mul_finrank (RatFunc (Qb p)) (T.M ⊤) (T.M V)] at h1
    have hpos : 0 < Module.finrank (RatFunc (Qb p)) (T.M ⊤) := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans (mul_comm _ _))
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds (Qb p) (T.M ⊤) (T.M V)
  choose π hπ using hπ0
  choose tb htb using fun b : Place (Qb p) (T.M ⊤) => exists_isUnif_thm b
  let e : Place (Qb p) (T.M V) → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap (T.M ⊤) (T.M V) (tb (π V')))
  have he : ∀ (V' : Place (Qb p) (T.M V)) (V0 : Place (Qb p) (T.M ⊤)) (s : T.M ⊤),
      V'.1.comap (algebraMap (T.M ⊤) (T.M V)) = V0.1 → IsUnif V0 s →
      e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap (T.M ⊤) (T.M V) s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨-, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ (Qb p) (T.M ⊤) (T.M V) e he
  have hπb : ∀ b, ∀ V' ∈ fixedFieldPlacesOver T.toPre0 V b, π V' = b := fun b V' hV' =>
    Subtype.ext ((hπ V').symm.trans hV')
  have hsum : ∀ b, (fixedFieldPlacesOver T.toPre0 V b).Finite ∧ (∀ V' ∈ fixedFieldPlacesOver T.toPre0 V b, 1 ≤ e V') ∧
      ∑ᶠ V' ∈ fixedFieldPlacesOver T.toPre0 V b, e V' = Module.finrank (T.M ⊤) (T.M V) := fun b => by
    obtain ⟨h1, h2, h3⟩ := hF2 b (tb b) (htb b)
    refine ⟨h1, fun V' hV' => ?_, ?_⟩
    · show 1 ≤ FunctionFieldAdelesRiemannRoch.ord V' _
      rw [hπb b V' hV']; exact h2 V' hV'
    · rw [← h3]
      exact finsum_mem_congr rfl fun V' hV' => by show FunctionFieldAdelesRiemannRoch.ord V' _ = _; rw [hπb b V' hV']
  have hone : ∀ V', e V' - 1 = 0 := fun V' => by
    obtain ⟨O, hO⟩ := exists_splitTower_place_over T ⊤ (π V')
    have hb : splitPlaceBelow T.toPre0 ⊤ O = π V' := Subtype.ext hO
    have hV' : V' ∈ fixedFieldPlacesOver T.toPre0 V (splitPlaceBelow T.toPre0 ⊤ O) := by rw [hb]; exact hπ V'
    obtain ⟨h1, h2, h3⟩ := hsum (splitPlaceBelow T.toPre0 ⊤ O)
    refine sub_eq_zero.mpr (AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂.forall_eq_one_of_finsum_eq_ncard _ h1 e h2 ?_ V' hV')
    rw [h3, hdeg, ncard_placesOver_eq_relIndex T V hV O]
  simp only [hone, finsum_zero, add_zero] at hrh
  rw [hdeg] at hrh
  linarith

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
