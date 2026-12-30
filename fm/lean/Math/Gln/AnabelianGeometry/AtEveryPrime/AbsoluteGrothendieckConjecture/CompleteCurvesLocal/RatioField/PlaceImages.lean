import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.RatioField.PlaceImages
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.PlaceStabilizers

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.DE
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem M_top_le_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : T.M ⊤ ≤ T.M V :=
  fun _ hz d hd => hz d ⟨hd.1, trivial⟩

scoped instance (priority := high) instAlgebraTopLevelFieldAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Algebra (T.M ⊤) (T.M V) :=
  (IntermediateField.inclusion (M_top_le_atEveryPrime T V)).toRingHom.toAlgebra

scoped instance (priority := high) instModuleTopLevelFieldAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Module (T.M ⊤) (T.M V) :=
  (instAlgebraTopLevelFieldAtEveryPrime T V).toModule

scoped instance instIsScalarTowerConstantsLevelAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : IsScalarTower (Qb p) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance instIsScalarTowerRatFuncLevelAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) :
    IsScalarTower (RatFunc (Qb p)) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_over_M_top_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] :
    FiniteDimensional (T.M ⊤) (T.M V) :=
  Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) (T.M ⊤) (T.M V)

theorem comap_comap_M_top_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : ValuationSubring T.KK) :
    (O.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
      O.comap (algebraMap (T.M ⊤) T.KK) := by
  ext z; rfl

def towerPlaceImageAtEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom, fun c => by
    show T.act ⟨_, T.D.inv_mem hd⟩ (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [← deckAction_eq_act_inl_of_mem₂_atEveryPrime (T.D.inv_mem hd), deckAction_algebraMap_const_atEveryPrime T (T.D.inv_mem hd)]
    exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]
      intro z _
      have : T.a d z ∈ O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom := by rw [h]; trivial
      have e : T.act ⟨_, T.D.inv_mem hd⟩ (T.a d z) = z := by
        rw [← deckAction_eq_act_inl_of_mem₂_atEveryPrime (T.D.inv_mem hd), deckAction_inv_deckAction₂_atEveryPrime hd]
      rw [ValuationSubring.mem_comap] at this
      exact e ▸ this)⟩

theorem mem_towerPlaceImage_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImageAtEveryPrime T hd O).1 ↔ T.a d⁻¹ z ∈ O.1 := by
  rw [deckAction_eq_act_inl_of_mem₂_atEveryPrime (T.D.inv_mem hd)]; exact Iff.rfl

theorem moves_towerPlaceImage_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) :
    T.MapsTowerPlaceTo d O (towerPlaceImageAtEveryPrime T hd O) :=
  ⟨hd, fun z => by rw [mem_towerPlaceImage_atEveryPrime, deckAction_inv_deckAction₂_atEveryPrime hd]⟩

theorem moves_place_unique_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsTowerPlaceTo d O O')
    (h2 : T.MapsTowerPlaceTo d O O'') : O' = O'' :=
  place_ext_mem fun z => by
    rw [← deckAction_deckAction_inv₂_atEveryPrime h1.1 z, ← h1.2, h2.2]

theorem moves_place_mul_atEveryPrime (T : Pre0AtEveryPrime A) {d e : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsTowerPlaceTo d O O')
    (h2 : T.MapsTowerPlaceTo e O' O'') : T.MapsTowerPlaceTo (e * d) O O'' :=
  ⟨T.D.mul_mem h2.1 h1.1, fun z => by rw [deckAction_mul_of_mem₂_atEveryPrime h2.1 h1.1, h1.2, h2.2]⟩

theorem moves_place_inv_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') :
    T.MapsTowerPlaceTo d⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by rw [h.2, deckAction_deckAction_inv₂_atEveryPrime h.1]⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
