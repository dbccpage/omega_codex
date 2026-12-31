import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.ExtensionCriterion

noncomputable section

namespace PadicSections.G.FunctionalGraphSubring

open Polynomial

variable {Ω L : Type} [Field Ω] [Field L]

theorem rev_eval {A K : Type} [CommRing A] [Field K] (f : A →+* K) (a : A) (ha : f a ≠ 0)
    (P : A[X]) :
    (f a) ^ P.natDegree * eval₂ f (f a)⁻¹ P =
      f (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * a ^ (P.natDegree - i)) := by
  rw [eval₂_eq_sum_range, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow, pow_sub₀ _ ha hi', inv_pow]
  ring

theorem loc_inv {G : Subring (Ω × L)} (hG : Fn G)
    (hmax : ∀ G' : Subring (Ω × L), G ≤ G' → Fn G' → G' ≤ G) (a : dom G)
    (ha : val hG a ≠ 0) : (a : Ω)⁻¹ ∈ dom G := by
  have ha0 : (a : Ω) ≠ 0 := by
    intro h0
    have : a = 0 := Subtype.ext h0
    exact ha (by rw [this, map_zero])
  refine ext_mem hG hmax _ (val hG a)⁻¹ fun P hP => ?_
  set s : dom G := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * a ^ (P.natDegree - i)
  have h1 := rev_eval (dom G).subtype a ha0 P
  have hP' : eval₂ (dom G).subtype (a : Ω)⁻¹ P = 0 := by
    rw [aeval_def] at hP; exact hP
  have hs : s = 0 := by
    apply Subtype.ext
    have : ((dom G).subtype s) = 0 := by
      rw [← h1]; simp only [Subring.coe_subtype] at hP' ⊢; rw [hP', mul_zero]
    simpa using this
  have h2 := rev_eval (val hG) a ha P
  change _ = val hG s at h2
  rw [hs, map_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ ha)

end PadicSections.G.FunctionalGraphSubring
