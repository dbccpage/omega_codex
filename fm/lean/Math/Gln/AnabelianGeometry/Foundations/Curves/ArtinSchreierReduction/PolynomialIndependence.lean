import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Statement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateEval {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) :
    Polynomial (Polynomial R) →+* L :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ι a) b

theorem bivariateEval_CC {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) (c : R) :
    BivariateEval ι a b (C (C c)) = ι c := by
  simp [BivariateEval]

theorem bivariateEval_C_X {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) :
    BivariateEval ι a b (C X) = a := by
  simp [BivariateEval]

theorem bivariateEval_X {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) (a b : L) :
    BivariateEval ι a b X = b := by
  simp [BivariateEval]

theorem bivariateEval_map {R S L : Type} [CommRing R] [CommRing S] [CommRing L] (f : R →+* S)
    (ι : S →+* L) (a b : L) (P : Polynomial (Polynomial R)) :
    BivariateEval ι a b (P.map (Polynomial.mapRingHom f)) = BivariateEval (ι.comp f) a b P := by
  unfold BivariateEval
  simp only [Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_map]
  congr 1
  ext r
  · simp
  · simp


theorem adjoin_adjoin_eq_top_of_generators {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z y : Y}
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    IntermediateField.adjoin (IntermediateField.adjoin K ({z} : Set Y)) ({y} : Set Y) = ⊤ := by
  rw [eq_top_iff]
  intro a _
  have h := IntermediateField.adjoin_adjoin_left K ({z} : Set Y) ({y} : Set Y)
  have ha : a ∈ IntermediateField.adjoin K (({z} : Set Y) ∪ {y}) := by
    rw [Set.singleton_union]; exact hgen a
  rw [← h] at ha
  exact (IntermediateField.mem_restrictScalars K).1 ha

theorem eq_zero_of_bivariateEval_eq_zero_of_degree_lt {K Y : Type} [Field K] [Field Y] [Algebra K Y] {z y : Y} {p : ℕ}
    (hz : Transcendental K z)
    (hdeg : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p) (hp : 0 < p)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (P : Polynomial (Polynomial K)) (hP : P.natDegree < p)
    (h0 : BivariateEval (algebraMap K Y) z y P = 0) : P = 0 := by
  classical
  set L := IntermediateField.adjoin K ({z} : Set Y) with hL
  let zL : L := ⟨z, IntermediateField.subset_adjoin K _ (Set.mem_singleton z)⟩
  let φ : Polynomial K →+* L := (Polynomial.aeval zL).toRingHom
  have hφ : ∀ r : Polynomial K, ((φ r : L) : Y) = Polynomial.aeval z r := by
    intro r
    change (L.val (Polynomial.aeval zL r)) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have hφi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have : Polynomial.aeval z r = 0 := by rw [← hφ, hr]; rfl
    by_contra hne
    exact hz ⟨r, hne, this⟩
  set q := P.map φ with hq
  have hcomp : (algebraMap L Y).comp φ = Polynomial.eval₂RingHom (algebraMap K Y) z := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change ((φ (C c) : L) : Y) = _
      rw [hφ]; simp
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change ((φ X : L) : Y) = _
      rw [hφ]; simp
  have hqy : Polynomial.aeval y q = 0 := by
    rw [hq, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact h0
  have : FiniteDimensional L Y := Module.finite_of_finrank_pos (by rw [hdeg]; exact hp)
  have hint : IsIntegral L y := IsIntegral.of_finite L y
  have hmin : (minpoly L y).natDegree = p := by
    rw [← IntermediateField.adjoin.finrank hint, adjoin_adjoin_eq_top_of_generators hgen]
    rw [IntermediateField.finrank_top']
    exact hdeg
  by_contra hP0
  have hq0 : q ≠ 0 := by
    rw [hq]
    intro h
    apply hP0
    exact Polynomial.map_injective φ hφi (by rw [h, Polynomial.map_zero])
  have hle := minpoly.degree_le_of_ne_zero L y hq0 hqy
  have hqd : q.natDegree = P.natDegree := by
    rw [hq]; exact Polynomial.natDegree_map_eq_of_injective hφi P
  have := Polynomial.natDegree_le_natDegree hle
  omega

end G
end PadicSections
