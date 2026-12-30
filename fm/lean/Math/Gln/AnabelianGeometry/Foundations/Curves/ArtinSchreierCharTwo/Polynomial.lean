import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

def artinSchreierPolyRatFunc (K : Type) [Field K] (p : ℕ) (f : RatFunc K) : (RatFunc K)[X] :=
  X ^ p - X - C f

variable {K : Type} [Field K] {p : ℕ} {f : RatFunc K}

def artinSchreierCoordZ (K : Type) [Field K] (p : ℕ) (f : RatFunc K) : AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  AdjoinRoot.of _ RatFunc.X

def artinSchreierCoordY (K : Type) [Field K] (p : ℕ) (f : RatFunc K) : AdjoinRoot (artinSchreierPolyRatFunc K p f) :=
  AdjoinRoot.root _

theorem artinSchreierCoordY_pow_sub : artinSchreierCoordY K p f ^ p - artinSchreierCoordY K p f = AdjoinRoot.of _ f := by
  have h := AdjoinRoot.eval₂_root (artinSchreierPolyRatFunc K p f)
  unfold artinSchreierPolyRatFunc at h
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] at h
  exact sub_eq_zero.1 h

theorem of_algebraMap_eq_aeval_artinSchreierCoordZ (q : K[X]) :
    AdjoinRoot.of (artinSchreierPolyRatFunc K p f) (algebraMap K[X] (RatFunc K) q) = aeval (artinSchreierCoordZ K p f) q := by
  induction q using Polynomial.induction_on with
  | C c => rw [RatFunc.algebraMap_C, aeval_C]; rfl
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  | monomial n c _ =>
    rw [map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_mul, map_pow, aeval_C, aeval_X]
    rfl

theorem of_mem_adjoin_artinSchreierCoordZ [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (r : RatFunc K) :
    AdjoinRoot.of (artinSchreierPolyRatFunc K p f) r ∈ IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set _) := by
  set S := IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f)))
  have hq : ∀ q : K[X], aeval (artinSchreierCoordZ K p f) q ∈ S := by
    intro q
    have h1 := Polynomial.aeval_mem_adjoin_singleton K (artinSchreierCoordZ K p f) (p := q)
    have h2 : Algebra.adjoin K {artinSchreierCoordZ K p f} ≤ S.toSubalgebra :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (IntermediateField.subset_adjoin _ _ rfl))
    exact h2 h1
  rw [← RatFunc.num_div_denom r, map_div₀, of_algebraMap_eq_aeval_artinSchreierCoordZ, of_algebraMap_eq_aeval_artinSchreierCoordZ]
  exact S.div_mem (hq _) (hq _)

theorem mem_adjoin_artinSchreierCoords [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] (a : AdjoinRoot (artinSchreierPolyRatFunc K p f)) :
    a ∈ IntermediateField.adjoin K ({artinSchreierCoordZ K p f, artinSchreierCoordY K p f} : Set _) := by
  set S := IntermediateField.adjoin K ({artinSchreierCoordZ K p f, artinSchreierCoordY K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f)))
  have hy : artinSchreierCoordY K p f ∈ S := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
  have hle : IntermediateField.adjoin K ({artinSchreierCoordZ K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))) ≤ S :=
    IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hL : ∀ r : RatFunc K, AdjoinRoot.of (artinSchreierPolyRatFunc K p f) r ∈ S := fun r => hle (of_mem_adjoin_artinSchreierCoordZ r)
  induction a using AdjoinRoot.induction_on with
  | ih g =>
    induction g using Polynomial.induction_on with
    | C c => rw [AdjoinRoot.mk_C]; exact hL c
    | add u v hu hv => rw [map_add]; exact S.add_mem hu hv
    | monomial n c _ =>
      rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact S.mul_mem (hL c) (pow_mem hy (n + 1))

theorem artinSchreier_adjoin_coords_eq_top [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] :
    IntermediateField.adjoin K ({artinSchreierCoordZ K p f, artinSchreierCoordY K p f} : Set (AdjoinRoot (artinSchreierPolyRatFunc K p f))) = ⊤ :=
  eq_top_iff.2 fun a _ => mem_adjoin_artinSchreierCoords a

theorem transcendental_artinSchreierCoordZ [Fact (Irreducible (artinSchreierPolyRatFunc K p f))] : Transcendental K (artinSchreierCoordZ K p f) := by
  rintro ⟨q, hq0, hq⟩
  apply hq0
  rw [← of_algebraMap_eq_aeval_artinSchreierCoordZ] at hq
  have h1 : algebraMap K[X] (RatFunc K) q = 0 :=
    (AdjoinRoot.of (artinSchreierPolyRatFunc K p f)).injective (hq.trans (map_zero _).symm)
  exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 h1

end G
end PadicSections
