import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.PlaceStabilizers

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.GA AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers.DE
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem M_top_le (T : Pre0 A) (V : Subgroup X.F) : T.M ⊤ ≤ T.M V :=
  fun _ hz d hd => hz d ⟨hd.1, trivial⟩

scoped instance (priority := high) instAlgebraTopLevelField (T : Pre0 A) (V : Subgroup X.F) : Algebra (T.M ⊤) (T.M V) :=
  (IntermediateField.inclusion (M_top_le T V)).toRingHom.toAlgebra

scoped instance (priority := high) instModuleTopLevelField (T : Pre0 A) (V : Subgroup X.F) : Module (T.M ⊤) (T.M V) :=
  (instAlgebraTopLevelField T V).toModule

theorem coe_algebraMap_M_top (T : Pre0 A) (V : Subgroup X.F) (z : T.M ⊤) :
    ((algebraMap (T.M ⊤) (T.M V) z : T.M V) : T.KK) = z := rfl

scoped instance instIsScalarTowerConstantsLevel (T : Pre0 A) (V : Subgroup X.F) : IsScalarTower (Qb p) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance instIsScalarTowerRatFuncLevel (T : Pre0 A) (V : Subgroup X.F) :
    IsScalarTower (RatFunc (Qb p)) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance isScalarTower_M_top (T : Pre0 A) (V : Subgroup X.F) : IsScalarTower (T.M ⊤) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_over_M_top (T : Pre0 A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] :
    FiniteDimensional (T.M ⊤) (T.M V) :=
  Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) (T.M ⊤) (T.M V)

theorem comap_comap_M_top (T : Pre0 A) (V : Subgroup X.F) (O : ValuationSubring T.KK) :
    (O.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
      O.comap (algebraMap (T.M ⊤) T.KK) := by
  ext z; rfl

def towerPlaceImage (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom, fun c => by
    show T.act ⟨_, T.D.inv_mem hd⟩ (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [← deckAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd), deckAction_algebraMap_const T (T.D.inv_mem hd)]
    exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]
      intro z _
      have : T.a d z ∈ O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom := by rw [h]; trivial
      have e : T.act ⟨_, T.D.inv_mem hd⟩ (T.a d z) = z := by
        rw [← deckAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd), deckAction_inv_deckAction₂ hd]
      rw [ValuationSubring.mem_comap] at this
      exact e ▸ this)⟩

theorem mem_towerPlaceImage (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImage T hd O).1 ↔ T.a d⁻¹ z ∈ O.1 := by
  rw [deckAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd)]; exact Iff.rfl

theorem moves_towerPlaceImage (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) :
    T.MapsTowerPlaceTo d O (towerPlaceImage T hd O) :=
  ⟨hd, fun z => by rw [mem_towerPlaceImage, deckAction_inv_deckAction₂ hd]⟩

theorem place_ext_mem {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
    {O O' : Place (Qb p) K} (h : ∀ z, z ∈ O.1 ↔ z ∈ O'.1) : O = O' :=
  Subtype.ext (SetLike.ext h)

theorem moves_place_unique (T : Pre0 A) {d : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsTowerPlaceTo d O O')
    (h2 : T.MapsTowerPlaceTo d O O'') : O' = O'' :=
  place_ext_mem fun z => by
    rw [← deckAction_deckAction_inv₂ h1.1 z, ← h1.2, h2.2]

theorem moves_place_mul (T : Pre0 A) {d e : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsTowerPlaceTo d O O')
    (h2 : T.MapsTowerPlaceTo e O' O'') : T.MapsTowerPlaceTo (e * d) O O'' :=
  ⟨T.D.mul_mem h2.1 h1.1, fun z => by rw [deckAction_mul_of_mem₂ h2.1 h1.1, h1.2, h2.2]⟩

theorem moves_place_inv (T : Pre0 A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsTowerPlaceTo d O O') :
    T.MapsTowerPlaceTo d⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by rw [h.2, deckAction_deckAction_inv₂ h.1]⟩

end
end AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters
