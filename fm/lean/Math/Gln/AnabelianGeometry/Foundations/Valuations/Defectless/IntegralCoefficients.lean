import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.IntegralityCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.PoleBoundStatement
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem mem_valuationSubring_of_monic_relation₃ {E : Type} [Field E] (A : ValuationSubring E) (N : ℕ) (a : ℕ → E)
    (ha : ∀ k < N, a k ∈ A) (h : E) (hrel : ∑ k ∈ Finset.range N, a k * h ^ k + h ^ N = 0) :
    h ∈ A := by
  by_contra hA
  have h1 : 1 < A.valuation h := lt_of_not_ge (fun h' => hA ((A.valuation_le_one_iff _).1 h'))
  have hg0 : A.valuation h ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  have hlt : A.valuation (∑ k ∈ Finset.range N, a k * h ^ k) < A.valuation (h ^ N) := by
    apply A.valuation.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ hg0)
    intro k hk
    rw [map_mul, map_pow, map_pow]
    have hk' := Finset.mem_range.1 hk
    calc A.valuation (a k) * A.valuation h ^ k ≤ A.valuation h ^ k :=
          mul_le_of_le_one_left' ((A.valuation_le_one_iff _).2 (ha k hk'))
      _ < A.valuation h ^ N := pow_lt_pow_right₀ h1 hk'
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [add_comm, hrel, map_zero, map_pow] at this
  exact pow_ne_zero _ hg0 this.symm

theorem esymm_mem_valuationSubring {L : Type} [Field L] (W : ValuationSubring L) (s : Multiset L)
    (h : ∀ z ∈ s, z ∈ W) (j : ℕ) : s.esymm j ∈ W := by
  unfold Multiset.esymm
  refine multiset_sum_mem _ (fun y hy => ?_)
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hy
  rw [Multiset.mem_powersetCard] at ht
  exact multiset_prod_mem _ (fun z hz => h z (Multiset.mem_of_le ht.1 hz))

theorem coeff_mem_of_roots_mem_vieta {L : Type} [Field L] [IsAlgClosed L] (W : ValuationSubring L)
    (p : Polynomial L) (hp : p.Monic) (hr : ∀ z, p.eval z = 0 → z ∈ W) :
    ∀ k, p.coeff k ∈ W := by
  intro k
  by_cases hk : k ≤ p.natDegree
  · have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [coeff_eq_esymm_roots_of_card hcard hk, hp.leadingCoeff, one_mul]
    exact W.mul_mem _ _ (W.pow_mem (W.neg_mem _ W.one_mem) _)
      (esymm_mem_valuationSubring W _ (fun z hz => hr z ((mem_roots hp.ne_zero).1 hz)) _)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact W.zero_mem

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem norm_coeff_le_one_of_aeval_mem (i : Fin M.n) (q : Polynomial Ω) (h : aeval M.t q ∈ M.V i) :
    ∀ μ, ‖b.j (q.coeff μ)‖ ≤ 1 := by
  by_cases hq : q = 0
  · intro μ; simp [hq]
  obtain ⟨c, hc, q', hq', rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq
  rw [← (M.V i).valuation_le_one_iff, map_mul, aeval_C, map_mul, ← polynomialEvalValuationRing_coe M i,
    polynomialEvalValuationRing_unit M i hq', mul_one] at h
  have hc1 := (valuation_algebraMap_le_one_iff_norm M i c).1 h
  intro μ
  rw [coeff_C_mul, map_mul, norm_mul, coeff_map]
  have : ‖b.j (b.O.subtype (q'.coeff μ))‖ ≤ 1 := (b.ok.2.2.1 _).1 (q'.coeff μ).2
  calc ‖b.j c‖ * ‖b.j (b.O.subtype (q'.coeff μ))‖ ≤ 1 * 1 :=
        mul_le_mul hc1 this (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

end
end PadicSections.G.LocalCurveModels
