import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.PlaceImages
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.SplitTowers.PlaceStabiliser

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime (F)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)
export _root_.AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (ArithAtEveryPrime)

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.SplitPlaceStabiliser
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem towerFixedField_top_le_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : T.M ⊤ ≤ T.M V :=
  fun _ hz d hd => hz d ⟨hd.1, trivial⟩

scoped instance (priority := high) instAlgebraTopLevelFieldAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Algebra (T.M ⊤) (T.M V) :=
  (IntermediateField.inclusion (towerFixedField_top_le_atEveryPrime T V)).toRingHom.toAlgebra

scoped instance (priority := high) instModuleTopLevelFieldAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Module (T.M ⊤) (T.M V) :=
  (instAlgebraTopLevelFieldAtEveryPrime T V).toModule

scoped instance instIsScalarTowerConstantsLevelAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : IsScalarTower (Qb p) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance instIsScalarTowerRatFuncLevelAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) :
    IsScalarTower (RatFunc (Qb p)) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_towerFixedField_over_top_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] :
    FiniteDimensional (T.M ⊤) (T.M V) :=
  Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) (T.M ⊤) (T.M V)

theorem comap_comap_towerFixedField_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : ValuationSubring T.KK) :
    (O.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
      O.comap (algebraMap (T.M ⊤) T.KK) := by
  ext z; rfl

def towerPlaceImageAtEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom, fun c => by
    show T.act ⟨_, T.D.inv_mem hd⟩ (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [← splitTowerAction_eq_act_inl_atEveryPrime (T.D.inv_mem hd), towerAction_algebraMap_const_atEveryPrime T (T.D.inv_mem hd)]
    exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]
      intro z _
      have : T.a d z ∈ O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom := by rw [h]; trivial
      have e : T.act ⟨_, T.D.inv_mem hd⟩ (T.a d z) = z := by
        rw [← splitTowerAction_eq_act_inl_atEveryPrime (T.D.inv_mem hd), splitTowerAction_inv_apply_atEveryPrime hd]
      rw [ValuationSubring.mem_comap] at this
      exact e ▸ this)⟩

theorem mem_towerPlaceImage_iff₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImageAtEveryPrime T hd O).1 ↔ T.a d⁻¹ z ∈ O.1 := by
  rw [splitTowerAction_eq_act_inl_atEveryPrime (T.D.inv_mem hd)]; exact Iff.rfl

theorem moves_towerPlaceImage₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) :
    T.SplitTowerMapsPlace d O (towerPlaceImageAtEveryPrime T hd O) :=
  ⟨hd, fun z => by rw [mem_towerPlaceImage_iff₂_atEveryPrime, splitTowerAction_inv_apply_atEveryPrime hd]⟩

theorem moves_place_unique₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.SplitTowerMapsPlace d O O')
    (h2 : T.SplitTowerMapsPlace d O O'') : O' = O'' :=
  place_ext_mem fun z => by
    rw [← splitTowerAction_apply_inv_atEveryPrime h1.1 z, ← h1.2, h2.2]

theorem moves_place_mul₂_atEveryPrime (T : Pre0AtEveryPrime A) {d e : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.SplitTowerMapsPlace d O O')
    (h2 : T.SplitTowerMapsPlace e O' O'') : T.SplitTowerMapsPlace (e * d) O O'' :=
  ⟨T.D.mul_mem h2.1 h1.1, fun z => by rw [splitTowerAction_mul_atEveryPrime h2.1 h1.1, h1.2, h2.2]⟩

theorem moves_place_inv₂_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.SplitTowerMapsPlace d O O') :
    T.SplitTowerMapsPlace d⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by rw [h.2, splitTowerAction_apply_inv_atEveryPrime h.1]⟩

end

end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂
