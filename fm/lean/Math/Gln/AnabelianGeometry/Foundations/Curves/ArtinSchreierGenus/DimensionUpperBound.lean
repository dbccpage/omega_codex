import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Lemmas
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.ExponentCount
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.AffineCoordinateRing
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Weight

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

theorem bivariateAeval_mem_span_monomials {p : ℕ} (hp : 1 ≤ p) (d : ℕ) (z y : Y) (n : ℕ) (R : K[X][X])
    (hR : R.natDegree < p) (hRn : BivariateWeightedDegree p d R ≤ n) :
    BivariateAeval z y R ∈ Submodule.span K
      ((fun q : ℕ × ℕ => z ^ q.1 * y ^ q.2) '' ↑(WeightedExponentSet p d n)) := by
  unfold BivariateAeval
  rw [Polynomial.coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjR : j ≤ R.natDegree := le_natDegree_of_mem_supp j hj
  have hjD : p * (R.coeff j).natDegree + d * j ≤ BivariateWeightedDegree p d R :=
    Finset.le_sup (f := fun j => p * (R.coeff j).natDegree + d * j) hj
  show aeval z (R.coeff j) * y ^ j ∈ _
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hiR : i ≤ (R.coeff j).natDegree := le_natDegree_of_mem_supp i hi
  rw [mul_assoc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), ?_, rfl⟩)
  simp only [WeightedExponentSet, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
    Set.mem_setOf_eq]
  have h1 : p * i ≤ p * (R.coeff j).natDegree := Nat.mul_le_mul_left p hiR
  have h2 : i ≤ p * i := Nat.le_mul_of_pos_left i (by omega)
  refine ⟨⟨by omega, by omega⟩, by omega⟩

theorem riemannRochSpace_single_le_span_monomials [IsAlgClosed K] {p : ℕ} [CharP K p] (hp : p.Prime) (f : K[X])
    (hd : 0 < f.natDegree) (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hz : Transcendental K z)
    (hy : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin K ({z, y} : Set Y)) (P : HPlace K Y)
    (hzP : z ∉ P.1)
    (hPv : ∀ t : Y, IsUnif P t → P.1.valuation z = P.1.valuation t ^ (-(p : ℤ))) (n : ℕ) :
    LSp (Finsupp.single P (n : ℤ)) ≤ Submodule.span K
      ((fun q : ℕ × ℕ => z ^ q.1 * y ^ q.2) '' ↑(WeightedExponentSet p f.natDegree n)) := by
  classical
  have hF := isFunField_of_artinSchreier_generators hp.two_le f z y hz hy hgen
  obtain ⟨-, hunif, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base K Y hF
  refine Submodule.span_le.2 fun x hx => ?_
  have hx' : InL (Finsupp.single P (n : ℤ)) x := hx
  have hoff : ∀ V : HPlace K Y, V ≠ P → x ∈ V.1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    have h := hx' V t ht
    rw [Finsupp.single_apply, if_neg (Ne.symm hV), neg_zero, zpow_zero] at h
    exact (V.1.valuation_le_one_iff x).1 h
  have hA := mem_adjoin_of_regular_off_infinity f z y hz hp hd hpd hy hgen P hzP x hoff
  obtain ⟨Q, hQ⟩ := (mem_adjoin_pair_iff_exists_bivariateAeval z y x).1 hA
  have hm := artinSchreierBivariatePoly_monic p hp.two_le f
  have hdeg := artinSchreierBivariatePoly_natDegree p hp.two_le f
  set R := Q %ₘ ArtinSchreierBivariatePoly p f with hRdef
  have hR : BivariateAeval z y R = x := by
    have h := congrArg (BivariateAeval z y) (modByMonic_add_div Q (ArtinSchreierBivariatePoly p f))
    rw [map_add, map_mul, bivariateAeval_P p f z y hy, zero_mul, add_zero, hQ] at h
    exact h
  have hP1 : ArtinSchreierBivariatePoly p f ≠ 1 := by
    intro h; rw [h, natDegree_one] at hdeg; have := hp.two_le; omega
  have hRdeg : R.natDegree < p := by
    have := natDegree_modByMonic_lt Q hm hP1
    rwa [hdeg] at this
  by_cases hR0 : R = 0
  · rw [← hR, hR0, map_zero]; exact Submodule.zero_mem _
  obtain ⟨t, ht⟩ := hunif P
  have ht0 := Voc_unif_ne_zero P ht
  have hv := valuation_bivariateAeval_pow_eq_weightedDegree p hp f hd hpd z y hy P hzP R hRdeg hR0
  have hxP := hx' P t ht
  rw [Finsupp.single_eq_same] at hxP
  rw [hR, hPv t ht] at hv
  have hle := pow_le_pow_left₀ (zero_le') hxP p
  rw [hv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hle
  have hz := le_of_zpow_le_zpow_of_lt_one₃ ht0 ht.1 hle
  have hRn : BivariateWeightedDegree p f.natDegree R ≤ n := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have : (p : ℤ) * (BivariateWeightedDegree p f.natDegree R : ℤ) ≤ (p : ℤ) * n := by linarith
    exact_mod_cast le_of_mul_le_mul_left this hp0
  rw [← hR]
  exact bivariateAeval_mem_span_monomials hp.one_lt.le f.natDegree z y n R hRdeg hRn

end G
end PadicSections
