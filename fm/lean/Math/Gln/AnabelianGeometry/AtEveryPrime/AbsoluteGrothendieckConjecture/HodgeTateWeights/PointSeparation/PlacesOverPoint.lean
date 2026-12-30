import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.PlacesOverPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Places

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Xc : R.CtxAtEveryPrime p} {A : R.ArithAtEveryPrime Xc} (T : R.Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n)

def placeUnderEmbeddingAtEveryPrime (O : ValuationSubring G.CC) (io : T.KK →+* G.CC) (hC : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) ∈ O)
    (hne : O.comap io ≠ ⊤) : Place (Qb p) T.KK := ⟨O.comap io, hC, hne⟩

theorem comap_ne_top_of_not_mem_atEveryPrime (O : ValuationSubring G.CC) (io : T.KK →+* G.CC) {z : T.KK} (hz : io z ∉ O) :
    O.comap io ≠ ⊤ := fun h => hz (by
  have : z ∈ O.comap io := by rw [h]; exact ValuationSubring.mem_top z
  exact this)
variable (V : Subgroup Xc.F)

theorem coordinate_sub_const_mem_fixedField_atEveryPrime (a : Qb p) : T.x - algebraMap (Qb p) T.KK a ∈ T.M V := by
  refine sub_mem (IntermediateField.algebraMap_mem _ _) ?_
  rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK]
  exact IntermediateField.algebraMap_mem _ _

theorem isUnif_placeUnderFixedField_of_parameter_atEveryPrime (O : Place (Qb p) T.KK) {t : T.KK} (ht : T.Par V O t) :
    IsUnif (TowerGaloisTheory.placeUnderFixedField₂AtEveryPrime T V O) (⟨t, ht.1⟩ : T.M V) := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  refine ⟨fun h => h2 (congrArg Subtype.val h), (comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 _).mpr h3,
    fun z hz => ?_⟩
  have hz' := (comap_valuation_lt_one_iff₆ (algebraMap (T.M V) T.KK) O.1 z).mp hz
  have ht0 : (⟨t, h1⟩ : T.M V) ≠ 0 := fun h => h2 (congrArg Subtype.val h)
  exact (TowerGaloisTheory.comap_valuation_le_iff₆ (algebraMap (T.M V) T.KK) O.1 ht0).mpr (h4 z z.2 hz')

theorem dx_local_parameter_eq_one_atEveryPrime [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (a : Qb p) :
    dx (Qb p) (T.M V) (⟨_, coordinate_sub_const_mem_fixedField_atEveryPrime T V a⟩ : T.M V) = 1 := by
  have e : (⟨_, coordinate_sub_const_mem_fixedField_atEveryPrime T V a⟩ : T.M V) =
      algebraMap (RatFunc (Qb p)) (T.M V) (algebraMap (Qb p)[X] (RatFunc (Qb p)) (X - C a)) := by
    apply Subtype.ext
    show T.x - algebraMap (Qb p) T.KK a = algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p)[X] (RatFunc (Qb p)) (X - C a))
    rw [map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]
    rfl
  rw [e]
  exact dx_X_sub_C_eq_one a

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
