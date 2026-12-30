import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def BivariateEvalAtPoint {k : Type} [Field k] (a b : k) : k[X][X] →+* k :=
  (evalRingHom a).comp (evalRingHom (C b))

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem bivariateEvalAtPoint_P (p : ℕ) (f : k[X]) (a b : k) (hab : b ^ p - b = f.eval a) :
    BivariateEvalAtPoint a b (ArtinSchreierBivariatePoly p f) = 0 := by
  simp [BivariateEvalAtPoint, ArtinSchreierBivariatePoly, hab]

theorem evalAtPoint_eq_zero_of_aeval_eq_zero (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (z y : Y)
    (hrel : y ^ p - y = aeval z f)
    (hind : ∀ R : k[X][X], R.natDegree < p → BivariateAeval z y R = 0 → R = 0)
    (a b : k) (hab : b ^ p - b = f.eval a) (Q : k[X][X]) (hQ : BivariateAeval z y Q = 0) :
    BivariateEvalAtPoint a b Q = 0 := by
  have hm := artinSchreierBivariatePoly_monic p hp f
  have hP1 : ArtinSchreierBivariatePoly p f ≠ 1 := by
    intro h
    have := artinSchreierBivariatePoly_natDegree p hp f
    rw [h, natDegree_one] at this; omega
  have hdeg : (Q %ₘ ArtinSchreierBivariatePoly p f).natDegree < p := by
    have := natDegree_modByMonic_lt Q hm hP1
    rwa [artinSchreierBivariatePoly_natDegree p hp f] at this
  have hsplit := modByMonic_add_div Q (ArtinSchreierBivariatePoly p f)
  have hev : BivariateAeval z y (Q %ₘ ArtinSchreierBivariatePoly p f) = 0 := by
    have := congrArg (BivariateAeval z y) hsplit
    rw [map_add, map_mul, bivariateAeval_P p f z y hrel, zero_mul, add_zero, hQ] at this
    exact this
  have h0 := hind _ hdeg hev
  rw [← hsplit, h0, zero_add, map_mul, bivariateEvalAtPoint_P p f a b hab, zero_mul]

theorem sub_bivariateEvalAtPoint_mem_span (a b : k) (Q : k[X][X]) :
    Q - C (C (BivariateEvalAtPoint a b Q)) ∈
      Ideal.span ({C (X - C a), X - C (C b)} : Set k[X][X]) := by
  have h1 : X - C (C b) ∣ Q - C (Q.eval (C b)) := X_sub_C_dvd_sub_C_eval
  have h2 : X - C a ∣ Q.eval (C b) - C ((Q.eval (C b)).eval a) := X_sub_C_dvd_sub_C_eval
  obtain ⟨u, hu⟩ := h1
  obtain ⟨w, hw⟩ := h2
  have : Q - C (C (BivariateEvalAtPoint a b Q)) = (X - C (C b)) * u + C (X - C a) * C w := by
    rw [← C_mul, ← hw, ← hu]
    simp [BivariateEvalAtPoint]
  rw [this]
  refine add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

end

end G
end PadicSections
