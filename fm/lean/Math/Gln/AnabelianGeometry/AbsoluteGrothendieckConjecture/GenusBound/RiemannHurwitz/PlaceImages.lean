import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.BranchPlaces

namespace AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.CrossedProductTowers.DE
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem fixedField_top_le (T : Pre0 A) (V : Subgroup X.F) : T.M ⊤ ≤ T.M V :=
  fun _ hz d hd => hz d ⟨hd.1, trivial⟩

scoped instance (priority := high) algebra_fixedField_top (T : Pre0 A) (V : Subgroup X.F) : Algebra (T.M ⊤) (T.M V) :=
  (IntermediateField.inclusion (fixedField_top_le T V)).toRingHom.toAlgebra

scoped instance (priority := high) module_fixedField_top (T : Pre0 A) (V : Subgroup X.F) : Module (T.M ⊤) (T.M V) :=
  (algebra_fixedField_top T V).toModule

theorem coe_algebraMap_fixedField_top (T : Pre0 A) (V : Subgroup X.F) (z : T.M ⊤) :
    ((algebraMap (T.M ⊤) (T.M V) z : T.M V) : T.KK) = z := rfl

scoped instance isScalarTower_const_fixedField (T : Pre0 A) (V : Subgroup X.F) : IsScalarTower (Qb p) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance isScalarTower_ratFunc_fixedField (T : Pre0 A) (V : Subgroup X.F) :
    IsScalarTower (RatFunc (Qb p)) (T.M ⊤) (T.M V) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance isScalarTower_fixedField_tower (T : Pre0 A) (V : Subgroup X.F) : IsScalarTower (T.M ⊤) (T.M V) T.KK :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem finiteDimensional_fixedField_top (T : Pre0 A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] :
    FiniteDimensional (T.M ⊤) (T.M V) :=
  Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) (T.M ⊤) (T.M V)

theorem comap_comap_fixedField_top (T : Pre0 A) (V : Subgroup X.F) (O : ValuationSubring T.KK) :
    (O.comap (algebraMap (T.M V) T.KK)).comap (algebraMap (T.M ⊤) (T.M V)) =
      O.comap (algebraMap (T.M ⊤) T.KK) := by
  ext z; rfl

def towerPlaceImageByElement (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) : Place (Qb p) T.KK :=
  ⟨O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom, fun c => by
    show T.act ⟨_, T.D.inv_mem hd⟩ (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [← towerAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd), towerAction_algebraMap_const₂ T (T.D.inv_mem hd)]
    exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]
      intro z _
      have : T.a d z ∈ O.1.comap (T.act ⟨_, T.D.inv_mem hd⟩ : T.KK ≃+* T.KK).toRingHom := by rw [h]; trivial
      have e : T.act ⟨_, T.D.inv_mem hd⟩ (T.a d z) = z := by
        rw [← towerAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd), towerAction_inv_apply_apply hd]
      rw [ValuationSubring.mem_comap] at this
      exact e ▸ this)⟩

theorem mem_towerPlaceImage_iff (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) (z : T.KK) :
    z ∈ (towerPlaceImageByElement T hd O).1 ↔ T.a d⁻¹ z ∈ O.1 := by
  rw [towerAction_eq_act_inl_of_mem₂ (T.D.inv_mem hd)]; exact Iff.rfl

theorem mv_img (T : Pre0 A) {d : X.F} (hd : d ∈ T.D) (O : Place (Qb p) T.KK) :
    T.MapsPlaceTo₃ d O (towerPlaceImageByElement T hd O) :=
  ⟨hd, fun z => by rw [mem_towerPlaceImage_iff, towerAction_inv_apply_apply hd]⟩

theorem place_ext_of_mem_iff₃ {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
    {O O' : Place (Qb p) K} (h : ∀ z, z ∈ O.1 ↔ z ∈ O'.1) : O = O' :=
  Subtype.ext (SetLike.ext h)

theorem place_move_unique (T : Pre0 A) {d : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsPlaceTo₃ d O O')
    (h2 : T.MapsPlaceTo₃ d O O'') : O' = O'' :=
  place_ext_of_mem_iff₃ fun z => by
    rw [← towerAction_apply_inv_apply h1.1 z, ← h1.2, h2.2]

theorem place_move_mul (T : Pre0 A) {d e : X.F} {O O' O'' : Place (Qb p) T.KK} (h1 : T.MapsPlaceTo₃ d O O')
    (h2 : T.MapsPlaceTo₃ e O' O'') : T.MapsPlaceTo₃ (e * d) O O'' :=
  ⟨T.D.mul_mem h2.1 h1.1, fun z => by rw [towerAction_mul_apply₂ h2.1 h1.1, h1.2, h2.2]⟩

theorem place_move_inv (T : Pre0 A) {d : X.F} {O O' : Place (Qb p) T.KK} (h : T.MapsPlaceTo₃ d O O') :
    T.MapsPlaceTo₃ d⁻¹ O' O :=
  ⟨T.D.inv_mem h.1, fun z => by rw [h.2, towerAction_apply_inv_apply h.1]⟩

end
end AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂
