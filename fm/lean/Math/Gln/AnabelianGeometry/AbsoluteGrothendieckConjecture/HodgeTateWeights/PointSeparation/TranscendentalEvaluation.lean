import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.TranscendentalValuations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial AbsoluteGrothendieck.L0
noncomputable section

section Abs
variable {k K : Type} [Field k] [Field K] (O : ValuationSubring K) (κ : k →+* K) (y : K) (a : k)

theorem exists_valuation_polynomial_eq_pow (h1 : ∀ P : k[X], P.eval a ≠ 0 → O.valuation (eval₂ κ y P) = 1) (P : k[X]) (hP : P ≠ 0) :
    ∃ m : ℕ, O.valuation (eval₂ κ y P) = O.valuation (y - κ a) ^ m := by
  obtain ⟨Q, hQ, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have hQa : Q.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
  set m := rootMultiplicity a P
  refine ⟨m, ?_⟩
  rw [hQ, eval₂_mul, eval₂_pow, map_mul, map_pow, h1 Q hQa, mul_one, eval₂_sub, eval₂_X, eval₂_C]

theorem exists_valuation_ratFunc_eq_pow_mul_inv_pow (h1 : ∀ P : k[X], P.eval a ≠ 0 → O.valuation (eval₂ κ y P) = 1) (φ : RatFunc k →+* K)
    (hφ : ∀ P : k[X], φ (algebraMap k[X] (RatFunc k) P) = eval₂ κ y P) (r : RatFunc k) (hr : r ≠ 0) :
    ∃ m e : ℕ, O.valuation (φ r) = O.valuation (y - κ a) ^ m * (O.valuation (y - κ a))⁻¹ ^ e := by
  obtain ⟨m, hm⟩ := exists_valuation_polynomial_eq_pow O κ y a h1 r.num (RatFunc.num_ne_zero hr)
  obtain ⟨e, he⟩ := exists_valuation_polynomial_eq_pow O κ y a h1 r.denom r.denom_ne_zero
  refine ⟨m, e, ?_⟩
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hφ, hφ, hm, he, div_eq_mul_inv, inv_pow]

end Abs

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (G : GaussField₂ p n)

def constantsEmbedding : Qb p →+* G.CC := G.io.comp (algebraMap (Qb p) ℂ_[p])

theorem constantsEmbedding_mem_constants (s : Qb p) : constantsEmbedding G s ∈ G.C' := (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩

theorem transcendental_of_not_mem_constants {y : G.CC} (hy : y ∉ G.C') : Transcendental G.C' y := by
  intro halg
  have : IsAlgClosed G.C' := G.C'_alg
  have hi : IsIntegral G.C' y := halg.isIntegral
  have hd : (minpoly G.C' y).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible G.C' (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one G.C' y hd
  apply hy
  rw [← hc]
  exact c.2

theorem exists_valuationSubring_centered {y : G.CC} (hy : y ∉ G.C') (a : Qb p) : ∃ O : ValuationSubring G.CC,
    (∀ c ∈ G.C', c ∈ O) ∧ (∀ c ∈ G.C', c ≠ 0 → O.valuation c = 1) ∧
    ∀ P : (Qb p)[X], eval₂ (constantsEmbedding G) y P ∈ O ∧ (P.eval a = 0 ↔ O.valuation (eval₂ (constantsEmbedding G) y P) < 1) := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_eval_eq_zero_iff y (transcendental_of_not_mem_constants G hy) ⟨constantsEmbedding G a, constantsEmbedding_mem_constants G a⟩
  let κ : Qb p →+* G.C' := (constantsEmbedding G).codRestrict G.C' (constantsEmbedding_mem_constants G)
  have hκ : ∀ P : (Qb p)[X], aeval y (P.map κ) = eval₂ (constantsEmbedding G) y P := by
    intro P
    rw [aeval_def, eval₂_map]
    rfl
  have hcst : ∀ (c : G.CC) (hc : c ∈ G.C'), aeval y (C (⟨c, hc⟩ : G.C')) = c := by
    intro c hc
    rw [aeval_C]
    rfl
  refine ⟨O, fun c hc => ?_, fun c hc hc0 => ?_, fun P => ?_⟩
  · have := (hO (C ⟨c, hc⟩)).1
    rwa [hcst c hc] at this
  · have h1 := (hO (C ⟨c, hc⟩)).1
    have h2 := (hO (C ⟨c, hc⟩)).2
    rw [hcst c hc] at h1 h2
    rw [eval_C] at h2
    refine le_antisymm ((O.valuation_le_one_iff c).mpr h1) (not_lt.mp fun h => ?_)
    exact hc0 (congrArg Subtype.val (h2.mpr h))
  · have h1 := (hO (P.map κ)).1
    have h2 := (hO (P.map κ)).2
    rw [hκ] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h2]
    have e : (P.map κ).eval ⟨constantsEmbedding G a, constantsEmbedding_mem_constants G a⟩ = κ (P.eval a) := by
      rw [eval_map, show (⟨constantsEmbedding G a, constantsEmbedding_mem_constants G a⟩ : G.C') = κ a from rfl, eval₂_hom]
    rw [e]
    constructor
    · intro h; rw [h, map_zero]
    · intro h; exact (map_eq_zero_iff κ κ.injective).mp h

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
