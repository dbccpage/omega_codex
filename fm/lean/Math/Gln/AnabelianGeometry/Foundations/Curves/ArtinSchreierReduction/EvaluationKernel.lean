import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.PolynomialIndependence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def ArtinSchreierPolyOverRing {R : Type} [CommRing R] (p : ℕ) (f : Polynomial R) :
    Polynomial (Polynomial R) :=
  X ^ p - (X + C f)

theorem artinSchreierPolyOverRing_monic {R : Type} [CommRing R] [Nontrivial R] {p : ℕ} (hp : 1 < p)
    (f : Polynomial R) : (ArtinSchreierPolyOverRing p f).Monic := by
  unfold ArtinSchreierPolyOverRing
  apply monic_X_pow_sub
  rw [degree_X_add_C]
  exact_mod_cast hp

theorem natDegree_artinSchreierPolyOverRing {R : Type} [CommRing R] [Nontrivial R] {p : ℕ} (hp : 1 < p)
    (f : Polynomial R) : (ArtinSchreierPolyOverRing p f).natDegree = p := by
  unfold ArtinSchreierPolyOverRing
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [natDegree_X_add_C, hp]

theorem artinSchreierPolyOverRing_ne_one {R : Type} [CommRing R] [Nontrivial R] {p : ℕ} (hp : 1 < p)
    (f : Polynomial R) : ArtinSchreierPolyOverRing p f ≠ 1 := by
  intro h
  have h2 := natDegree_artinSchreierPolyOverRing hp f
  rw [h, natDegree_one] at h2
  omega

theorem bivariateEval_artinSchreierPolyOverRing_eq_zero {R L : Type} [CommRing R] [CommRing L] (ι : R →+* L) {p : ℕ}
    (f : Polynomial R) {a b : L} (heq : b ^ p - b = BivariateEval ι a b (C f)) :
    BivariateEval ι a b (ArtinSchreierPolyOverRing p f) = 0 := by
  unfold ArtinSchreierPolyOverRing
  rw [map_sub, map_pow, map_add, bivariateEval_X]
  linear_combination heq

theorem artinSchreier_reduction_kernel {K : Type} [Field K] (w : ValuationSubring K) {Y : Type} [Field Y]
    [Algebra K Y] {Y₀ : Type} [Field Y₀] [Algebra (IsLocalRing.ResidueField w) Y₀]
    {p : ℕ} (hp : 1 < p) (f : Polynomial w) {z y : Y} {z₀ y₀ : Y₀}
    (hz : Transcendental K z)
    (hdeg : Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = p)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y))
    (heq : y ^ p - y = BivariateEval ((algebraMap K Y).comp w.subtype) z y (C f))
    (heq₀ : y₀ ^ p - y₀ = BivariateEval
      ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp (IsLocalRing.residue w)) z₀ y₀ (C f))
    (P : Polynomial (Polynomial w))
    (h0 : BivariateEval ((algebraMap K Y).comp w.subtype) z y P = 0) :
    BivariateEval ((algebraMap (IsLocalRing.ResidueField w) Y₀).comp
      (IsLocalRing.residue w)) z₀ y₀ P = 0 := by
  set Φ := ArtinSchreierPolyOverRing p f with hΦ
  have hm : Φ.Monic := artinSchreierPolyOverRing_monic hp f
  have hdec := modByMonic_add_div P Φ
  have hr0 : BivariateEval ((algebraMap K Y).comp w.subtype) z y (P %ₘ Φ) = 0 := by
    have e1 := congrArg (BivariateEval ((algebraMap K Y).comp w.subtype) z y) hdec
    rw [map_add, map_mul, bivariateEval_artinSchreierPolyOverRing_eq_zero _ f heq, zero_mul, add_zero, h0] at e1
    exact e1
  have hlt : (P %ₘ Φ).natDegree < p := by
    have := natDegree_modByMonic_lt P hm (artinSchreierPolyOverRing_ne_one hp f)
    have h2 : Φ.natDegree = p := natDegree_artinSchreierPolyOverRing hp f
    omega
  have hmap : (P %ₘ Φ).map (Polynomial.mapRingHom w.subtype) = 0 := by
    apply eq_zero_of_bivariateEval_eq_zero_of_degree_lt hz hdeg (by omega) hgen
    · exact lt_of_le_of_lt (natDegree_map_le) hlt
    · rw [bivariateEval_map]; exact hr0
  have hinj : Function.Injective (Polynomial.mapRingHom w.subtype) :=
    Polynomial.map_injective _ (Subtype.val_injective)
  have hr : P %ₘ Φ = 0 := by
    apply Polynomial.map_injective _ hinj
    rw [hmap, Polynomial.map_zero]
  rw [← hdec, hr, zero_add, map_mul, bivariateEval_artinSchreierPolyOverRing_eq_zero _ f heq₀, zero_mul]

end G
end PadicSections
