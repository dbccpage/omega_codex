import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ExponentDivision

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open MvPolynomial in
theorem exists_relation_totalDegree_lt {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F]
    [Algebra K F] [IsScalarTower K Ω F] (p : ℕ) (hp : p.Prime) [CharP K p] [IsAlgClosed Ω]
    (F₀ : Subfield F)
    (hlin : ∀ (n : ℕ) (x : Fin n → F), (∀ i, x i ∈ F₀) → LinearIndependent K x → LinearIndependent Ω x)
    (v : Fin 2 → F) (hv : ∀ j, v j ∈ F₀) (P : MvPolynomial (Fin 2) K) (hP : P ≠ 0)
    (hPv : aeval v P = 0) (hj : ∀ j, pderiv j P = 0) :
    ∃ P' : MvPolynomial (Fin 2) K, P' ≠ 0 ∧ aeval v P' = 0 ∧ P'.totalDegree < P.totalDegree := by
  have hdv := dvd_exponent_of_pderiv_eq_zero p P hj
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  haveI : ExpChar F p := ExpChar.prime hp
  have hr : ∀ m : Fin 2 →₀ ℕ, ∃ z : Ω, z ^ p = algebraMap K Ω (P.coeff m) := fun m =>
    IsAlgClosed.exists_pow_nat_eq _ hp.pos
  choose r hr using hr
  let d := ExponentDivPrime p
  let Q : MvPolynomial (Fin 2) Ω := ∑ m ∈ P.support, monomial (d m) (r m)
  have hQv : aeval v Q ^ p = aeval v P := by
    rw [aeval_eq_sum_support_coeff_mul_prod v P, map_sum, sum_pow_char]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, mul_pow, ← map_pow, hr, exponentDivPrime_prod p v m (hdv m hm),
      ← IsScalarTower.algebraMap_apply]
  have hQ0 : aeval v Q = 0 := by
    rw [hPv] at hQv; exact pow_eq_zero_iff hp.ne_zero |>.mp hQv
  obtain ⟨m₀, hm₀⟩ : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hP (support_eq_empty.mp h))
  have hQne : Q ≠ 0 := by
    intro hQ
    have hc := congrArg (coeff (d m₀)) hQ
    rw [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero, Finset.sum_eq_single m₀] at hc
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl] at hc
      have := hr m₀
      rw [hc, zero_pow hp.ne_zero] at this
      exact CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm₀ ((algebraMap K Ω).injective (by rw [← this, map_zero]))
    · intro b hb hb0
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
      intro h; exact hb0 (exponentDivPrime_inj p b m₀ (hdv b hb) (hdv m₀ hm₀) h)
    · intro h; exact absurd hm₀ h
  obtain ⟨P', hP'0, hP's, hP'v⟩ := exists_relation_descent_of_linearDisjoint F₀ hlin v hv Q hQne hQ0
  refine ⟨P', hP'0, hP'v, ?_⟩
  have hpos : 0 < P.totalDegree := by
    by_contra h0
    have h0' : P.totalDegree = 0 := by omega
    rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0'
    rw [h0', aeval_C] at hPv
    apply hP; rw [h0', (algebraMap K F).injective (hPv.trans (map_zero _).symm), map_zero]
  have hle : P'.totalDegree ≤ P.totalDegree / p := by
    refine Finset.sup_le fun m' hm' => ?_
    have hq := hP's hm'
    have := support_sum hq
    simp only [Finset.mem_biUnion] at this
    obtain ⟨m, hm, hm2⟩ := this
    have := support_monomial_subset hm2
    rw [Finset.mem_singleton] at this
    subst this
    rw [Nat.le_div_iff_mul_le hp.pos, exponentDivPrime_deg p m (hdv m hm)]
    exact le_totalDegree hm
  exact lt_of_le_of_lt hle (Nat.div_lt_self hpos hp.one_lt)

end PadicSections.G.Mv
