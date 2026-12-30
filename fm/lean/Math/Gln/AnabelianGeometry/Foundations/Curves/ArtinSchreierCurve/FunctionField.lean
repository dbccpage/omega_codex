import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Irreducible
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCurve.Defs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

theorem mem_adjoin_artinSchreierZ_artinSchreierY [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (a : AdjoinRoot (artinSchreierRatFuncPoly K p f)) :
    a ∈ IntermediateField.adjoin K ({artinSchreierZ K p f, artinSchreierY K p f} : Set _) := by
  set S := IntermediateField.adjoin K ({artinSchreierZ K p f, artinSchreierY K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f)))
  have hz : artinSchreierZ K p f ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
  have hy : artinSchreierY K p f ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  have hq : ∀ q : K[X], aeval (artinSchreierZ K p f) q ∈ S := by
    intro q
    have h1 := Polynomial.aeval_mem_adjoin_singleton K (artinSchreierZ K p f) (p := q)
    have h2 : Algebra.adjoin K {artinSchreierZ K p f} ≤ S.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hz)
    exact h2 h1
  have hL : ∀ r : RatFunc K, AdjoinRoot.of (artinSchreierRatFuncPoly K p f) r ∈ S := by
    intro r
    rw [← RatFunc.num_div_denom r, map_div₀, of_algebraMap_eq_aeval_artinSchreierZ, of_algebraMap_eq_aeval_artinSchreierZ]
    exact S.div_mem (hq _) (hq _)
  induction a using AdjoinRoot.induction_on with
  | ih g =>
    induction g using Polynomial.induction_on with
    | C c => rw [AdjoinRoot.mk_C]; exact hL c
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
    | monomial n c _ =>
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact S.mul_mem (hL c) (pow_mem hy (n + 1))

theorem adjoin_artinSchreier_coords_eq_top [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] :
    IntermediateField.adjoin K ({artinSchreierZ K p f, artinSchreierY K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f))) = ⊤ :=
  eq_top_iff.2 fun a _ => mem_adjoin_artinSchreierZ_artinSchreierY a

theorem transcendental_artinSchreierZ [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] :
    Transcendental K (artinSchreierZ K p f) := by
  rintro ⟨q, hq0, hq⟩
  apply hq0
  rw [← of_algebraMap_eq_aeval_artinSchreierZ] at hq
  have h1 : algebraMap K[X] (RatFunc K) q = 0 :=
    (AdjoinRoot.of (artinSchreierRatFuncPoly K p f)).injective (hq.trans (map_zero _).symm)
  exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 h1

end G
end PadicSections

namespace PadicSections
namespace G
open Polynomial PadicSections.B
variable {K : Type} [Field K] {p : ℕ} {f : K[X]}

theorem isAlgebraic_artinSchreierY [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (hp : 2 ≤ p) :
    IsAlgebraic (IntermediateField.adjoin K ({artinSchreierZ K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f))))
      (artinSchreierY K p f) := by
  set L' := IntermediateField.adjoin K ({artinSchreierZ K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f)))
  have hmem : aeval (artinSchreierZ K p f) f ∈ L' := by
    have h1 := Polynomial.aeval_mem_adjoin_singleton K (artinSchreierZ K p f) (p := f)
    have h2 : Algebra.adjoin K {artinSchreierZ K p f} ≤ L'.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (IntermediateField.subset_adjoin _ _ rfl))
    exact h2 h1
  let c : L' := ⟨_, hmem⟩
  refine ⟨X ^ p - X - C c, (monic_X_pow_sub_X_sub_C p hp c).ne_zero, ?_⟩
  rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
  change artinSchreierY K p f ^ p - artinSchreierY K p f - aeval (artinSchreierZ K p f) f = 0
  rw [artinSchreierY_pow_sub_self, of_algebraMap_eq_aeval_artinSchreierZ, sub_self]

theorem isAlgebraic_adjoin_artinSchreierZ [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (hp : 2 ≤ p) :
    Algebra.IsAlgebraic (IntermediateField.adjoin K ({artinSchreierZ K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f))))
      (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := by
  set L' := IntermediateField.adjoin K ({artinSchreierZ K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f)))
  have hle : IntermediateField.adjoin K ({artinSchreierZ K p f, artinSchreierY K p f} : Set (AdjoinRoot (artinSchreierRatFuncPoly K p f))) ≤
      (algebraicClosure L' (AdjoinRoot (artinSchreierRatFuncPoly K p f))).restrictScalars K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨artinSchreierZ K p f, IntermediateField.subset_adjoin K _ rfl⟩ : L'))
    · exact mem_algebraicClosure_iff.mpr (isAlgebraic_artinSchreierY hp)
  rw [adjoin_artinSchreier_coords_eq_top] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.mp (hle IntermediateField.mem_top)⟩

theorem isFunField_artinSchreierAdjoinRoot [IsAlgClosed K] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (hp : 2 ≤ p) :
    IsFunField K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) := by
  classical
  refine ⟨⟨{artinSchreierZ K p f, artinSchreierY K p f}, ?_⟩, ⟨artinSchreierZ K p f, transcendental_artinSchreierZ, isAlgebraic_adjoin_artinSchreierZ hp⟩, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]; exact adjoin_artinSchreier_coords_eq_top
  · intro a ha
    exact RingHom.mem_range.mp (minpoly.mem_range_of_degree_eq_one K a
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible ha.isIntegral)))

theorem exists_isGenus_artinSchreierAdjoinRoot [IsAlgClosed K] [Fact (Irreducible (artinSchreierRatFuncPoly K p f))] (hp : 2 ≤ p) :
    ∃ g : ℕ, IsGenus K (AdjoinRoot (artinSchreierRatFuncPoly K p f)) g :=
  (PadicSections.V.CBaseT_base K _ (isFunField_artinSchreierAdjoinRoot hp)).1

end G
end PadicSections
