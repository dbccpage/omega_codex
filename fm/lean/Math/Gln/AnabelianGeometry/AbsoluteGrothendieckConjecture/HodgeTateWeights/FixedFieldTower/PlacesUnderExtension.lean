import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.ValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.ContinuityFiniteness

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section
variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra L K] [Algebra k L] [Algebra k K]

theorem valuationSubring_eq_top_of_comap_eq_top [Algebra.IsIntegral L K] (O : ValuationSubring K) (h : O.comap (algebraMap L K) = ⊤) : O = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hL : ∀ c : L, algebraMap L K c ∈ O := fun c => by
    have : c ∈ O.comap (algebraMap L K) := by rw [h]; trivial
    exact this
  letI : Algebra L O := ((algebraMap L K).codRestrict O.toSubring hL).toAlgebra
  haveI : IsScalarTower L O K := IsScalarTower.of_algebraMap_eq fun c => rfl
  have hi : IsIntegral O x := (Algebra.IsIntegral.isIntegral (R := L) x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]
  exact y.2

variable (hk : ∀ c : k, algebraMap k K c = algebraMap L K (algebraMap k L c))
include hk

def placeBelowIntegralExtension [Algebra.IsIntegral L K] (O : Place k K) : Place k L :=
  ⟨O.1.comap (algebraMap L K), fun c => by rw [ValuationSubring.mem_comap, ← hk]; exact O.2.1 c,
    fun h => O.2.2 (valuationSubring_eq_top_of_comap_eq_top O.1 h)⟩

theorem placeBelowIntegralExtension_val [Algebra.IsIntegral L K] (O : Place k K) : (placeBelowIntegralExtension hk O).1 = O.1.comap (algebraMap L K) := rfl

def chosenPlaceAbove (V : Place k L) : Place k K :=
  ⟨(AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := K) V.1).choose, fun c => by
      have e := (AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := K) V.1).choose_spec
      have : algebraMap k L c ∈ ((AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := K) V.1).choose).comap (algebraMap L K) := by
        rw [e]; exact V.2.1 c
      rw [hk]; exact this,
    fun h => V.2.2 (by
      have e := (AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := K) V.1).choose_spec
      rw [h] at e
      rw [← e]
      ext x
      simp)⟩

theorem chosenPlaceAbove_val (V : Place k L) : (chosenPlaceAbove hk V).1.comap (algebraMap L K) = V.1 :=
  (AbsoluteGrothendieck.ClassGroupPTorsion.exists_valuationSubring_comap_eq₂ (Ω := K) V.1).choose_spec

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
