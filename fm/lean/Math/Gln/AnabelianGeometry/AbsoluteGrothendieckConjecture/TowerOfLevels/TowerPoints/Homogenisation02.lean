import Mathlib

namespace AbsoluteGrothendieck.LevelTower.Tw
noncomputable section
open MvPolynomial

theorem tw_hom_smul {ι R K : Type*} [CommRing R] [Field K] [Algebra R K] {G : MvPolynomial ι R} {N : ℕ}
    (hG : G.IsHomogeneous N) (c : K) (v : ι → K) : aeval (c • v) G = c ^ N * aeval v G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = N := by
    have := hG (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [aeval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

def twHom {ι R : Type*} [CommRing R] (i0 : ι) (g : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ k ∈ Finset.range (g.totalDegree + 1), X i0 ^ (g.totalDegree - k) * homogeneousComponent k g

theorem tw_hom_isHom {ι R : Type*} [CommRing R] (i0 : ι) (g : MvPolynomial ι R) :
    (twHom i0 g).IsHomogeneous g.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k ≤ g.totalDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have := ((isHomogeneous_X R i0).pow (g.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k g)
  rwa [one_mul, Nat.sub_add_cancel hk'] at this

theorem tw_hom_eval {ι R K : Type*} [CommRing R] [CommRing K] [Algebra R K] (i0 : ι) (g : MvPolynomial ι R)
    (v : ι → K) (hv : v i0 = 1) : aeval v (twHom i0 g) = aeval v g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  simp only [twHom, map_sum, map_mul, map_pow, aeval_X, hv, one_pow, one_mul]

end
end AbsoluteGrothendieck.LevelTower.Tw
