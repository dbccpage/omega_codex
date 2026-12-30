import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def ArtinSchreierPolyOverAdjoin (p : ℕ) (f : K[X]) (z : Y) : (IntermediateField.adjoin K ({z} : Set Y))[X] :=
  X ^ p - X - C (aeval (IntermediateField.AdjoinSimple.gen K z) f)

theorem artinSchreierPolyOverAdjoin_monic {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z : Y) :
    (ArtinSchreierPolyOverAdjoin p f z).Monic := by
  unfold ArtinSchreierPolyOverAdjoin
  rw [sub_sub]
  apply Polynomial.monic_X_pow_sub
  calc degree (X + C _ : (IntermediateField.adjoin K ({z} : Set Y))[X]) ≤ 1 := by
        compute_degree
    _ < p := by exact_mod_cast (show 1 < p by omega)

theorem artinSchreierPolyOverAdjoin_natDegree {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z : Y) :
    (ArtinSchreierPolyOverAdjoin p f z).natDegree = p := by
  unfold ArtinSchreierPolyOverAdjoin
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow]
  calc natDegree (X + C _ : (IntermediateField.adjoin K ({z} : Set Y))[X]) ≤ 1 := by
        compute_degree
    _ < p := by omega

theorem artinSchreierPolyOverAdjoin_aeval {p : ℕ} (f : K[X]) (z y : Y) (hy : y ^ p - y = aeval z f) :
    aeval y (ArtinSchreierPolyOverAdjoin p f z) = 0 := by
  unfold ArtinSchreierPolyOverAdjoin
  simp only [map_sub, map_pow, aeval_X, aeval_C]
  rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, sub_self]

theorem adjoin_simple_adjoin_simple_eq_top {z y : Y}
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    IntermediateField.adjoin (IntermediateField.adjoin K ({z} : Set Y)) ({y} : Set Y) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h := IntermediateField.adjoin_simple_adjoin_simple K z y
  have ha := hgen a
  rw [← h] at ha
  exact ha

theorem isIntegral_adjoin_of_artinSchreier {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z y : Y) (hy : y ^ p - y = aeval z f) :
    IsIntegral (IntermediateField.adjoin K ({z} : Set Y)) y :=
  ⟨ArtinSchreierPolyOverAdjoin p f z, artinSchreierPolyOverAdjoin_monic hp f z, by
    rw [← aeval_def]; exact artinSchreierPolyOverAdjoin_aeval f z y hy⟩

theorem finiteDimensional_adjoin_and_finrank_le_of_artinSchreier {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z y : Y) (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    FiniteDimensional (IntermediateField.adjoin K ({z} : Set Y)) Y ∧
      Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y ≤ p := by
  have hint := isIntegral_adjoin_of_artinSchreier hp f z y hy
  have hfd := IntermediateField.adjoin.finiteDimensional hint
  have hr := IntermediateField.adjoin.finrank hint
  rw [adjoin_simple_adjoin_simple_eq_top hgen] at hfd hr
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  rw [IntermediateField.finrank_top'] at hr
  rw [hr]
  have hP0 : ArtinSchreierPolyOverAdjoin p f z ≠ 0 := (artinSchreierPolyOverAdjoin_monic hp f z).ne_zero
  have hd := minpoly.degree_le_of_ne_zero (A := IntermediateField.adjoin K ({z} : Set Y)) (x := y) hP0
    (artinSchreierPolyOverAdjoin_aeval f z y hy)
  have := natDegree_le_natDegree hd
  rwa [artinSchreierPolyOverAdjoin_natDegree hp f z] at this

theorem mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed [IsAlgClosed K] (a : Y) (ha : IsAlgebraic K a) :
    a ∈ Set.range (algebraMap K Y) := by
  have hint : IsIntegral K a := ha.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  exact minpoly.mem_range_of_degree_eq_one K a hd

theorem isFunField_of_artinSchreier_generators [IsAlgClosed K] {p : ℕ} (hp : 2 ≤ p) (f : K[X]) (z y : Y)
    (hz : Transcendental K z) (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    B.IsFunField K Y := by
  classical
  refine ⟨⟨{z, y}, ?_⟩, ⟨z, hz, ?_⟩, fun a ha => mem_range_algebraMap_of_isAlgebraic_of_isAlgClosed a ha⟩
  · rw [eq_top_iff]
    intro a _
    simpa using hgen a
  · have := (finiteDimensional_adjoin_and_finrank_le_of_artinSchreier hp f z y hy hgen).1
    exact Algebra.IsAlgebraic.of_finite _ _

end G
end PadicSections
