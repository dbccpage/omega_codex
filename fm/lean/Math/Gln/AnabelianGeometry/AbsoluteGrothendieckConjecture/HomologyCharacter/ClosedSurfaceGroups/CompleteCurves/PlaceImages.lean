import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.PlaceImages
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.PlaceStabiliser

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (place_ext_mem)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.Pre0


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem towerFixedField_top_le (T : Pre0 A) (V : Subgroup X.F) : T.M ⊤ ≤ T.M V :=
  fun _ hz d hd => hz d ⟨hd.1, trivial⟩

scoped instance (priority := high) instAlgebraTopLevelField (T : Pre0 A) (V : Subgroup X.F) : Algebra (T.M ⊤) (T.M V) :=
  (IntermediateField.inclusion (towerFixedField_top_le T V)).toRingHom.toAlgebra

scoped instance (priority := high) instModuleTopLevelField (T : Pre0 A) (V : Subgroup X.F) : Module (T.M ⊤) (T.M V) :=
  (instAlgebraTopLevelField T V).toModule

scoped instance instIsScalarTowerConstantsLevel (T : Pre0 A) (V : Subgroup X.F) : IsScalarTower (Qb p) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance instIsScalarTowerRatFuncLevel (T : Pre0 A) (V : Subgroup X.F) :
    IsScalarTower (RatFunc (Qb p)) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_towerFixedField_over_top (T : Pre0 A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] :
    FiniteDimensional (T.M ⊤) (T.M V) :=
  Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) (T.M ⊤) (T.M V)

theorem comap_comap_towerFixedField (T : Pre0 A) (V : Subgroup X.F) (O : ValuationSubring T.KK) :
    (O.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
      O.comap (algebraMap (T.M ⊤) T.KK) := by
  ext z; rfl

def towerPlaceImage (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom, fun c => by
    show T.act ⟨_, T.D.inv_mem hd⟩ (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [← splitTowerAction_eq_act_inl (T.D.inv_mem hd), towerAction_algebraMap_const T (T.D.inv_mem hd)]
    exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]
      intro z _
      have : T.a d z ∈ O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom := by rw [h]; trivial
      have e : T.act ⟨_, T.D.inv_mem hd⟩ (T.a d z) = z := by
        rw [← splitTowerAction_eq_act_inl (T.D.inv_mem hd), splitTowerAction_inv_apply hd]
      rw [ValuationSubring.mem_comap] at this
      exact e ▸ this)⟩

theorem mem_towerPlaceImage_iff₂ (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImage T hd O).1 ↔ T.a d⁻¹ z ∈ O.1 := by
  rw [splitTowerAction_eq_act_inl (T.D.inv_mem hd)]; exact Iff.rfl

theorem moves_towerPlaceImage₂ (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) :
    T.SplitTowerMapsPlace d O (towerPlaceImage T hd O) :=
  ⟨hd, fun z => by rw [mem_towerPlaceImage_iff₂, splitTowerAction_inv_apply hd]⟩

theorem moves_place_unique₂ (T : Pre0 A) {d : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.SplitTowerMapsPlace d O O')
    (h2 : T.SplitTowerMapsPlace d O O'') : O' = O'' :=
  place_ext_mem fun z => by
    rw [← splitTowerAction_apply_inv h1.1 z, ← h1.2, h2.2]

theorem moves_place_mul₂ (T : Pre0 A) {d e : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.SplitTowerMapsPlace d O O')
    (h2 : T.SplitTowerMapsPlace e O' O'') : T.SplitTowerMapsPlace (e * d) O O'' :=
  ⟨T.D.mul_mem h2.1 h1.1, fun z => by rw [splitTowerAction_mul h2.1 h1.1, h1.2, h2.2]⟩

theorem moves_place_inv₂ (T : Pre0 A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.SplitTowerMapsPlace d O O') :
    T.SplitTowerMapsPlace d⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by rw [h.2, splitTowerAction_apply_inv h.1]⟩

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
