import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems

universe u

namespace PadicSections
namespace V

open B Polynomial

section Deg1

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem CPDeg1_alg (hF : IsFunField k F) {a : F} (ha : Transcendental k a) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k {a}) F := by
  obtain ⟨-, ⟨x, hx, halg⟩, -⟩ := hF
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k {x}) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 halg
  have htb : IsTranscendenceBasis k (fun _ : PUnit.{u+1} => x) := by
    refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const]; exact h1
  have hta : IsTranscendenceBasis k (fun _ : PUnit.{u+1} => a) :=
    (algebraicIndependent_unique_type_iff.2 ha).isTranscendenceBasis_of_trdeg_le_of_finite
      htb.cardinalMk_eq_trdeg.symm.le
  have h2 := hta.isAlgebraic_field
  rw [Set.range_const] at h2
  exact h2

theorem CPDeg1_vconst (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap k F c) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero (algebraMap k F)).2 hc)
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 h2)

theorem CPDeg1_poly [IsAlgClosed k] (V : HPlace k F) {a : F}
    (hne : ∀ c : k, V.1.valuation (a - algebraMap k F c) = 1) :
    ∀ (n : ℕ) (p : k[X]), p.natDegree = n → p ≠ 0 → V.1.valuation (aeval a p) = 1 := by
  intro n
  induction n with
  | zero =>
    intro p hp hp0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp, aeval_C]
    exact CPDeg1_vconst V (fun h => hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hp, h, C_0]))
  | succ n ih =>
    intro p hp hp0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree hp0, hp]; exact_mod_cast Nat.succ_ne_zero n)
    have hfac := (mul_divByMonic_eq_iff_isRoot (p := p) (a := r)).2 hr
    have hq0 : p /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at hfac; exact hp0 hfac.symm
    have hqd : (p /ₘ (X - C r)).natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, hp]; rfl
    rw [← hfac, map_mul, map_mul, ih _ hqd hq0, mul_one, map_sub, aeval_X, aeval_C]
    exact hne r

end Deg1


section Deg1b

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem CPDeg1_value [IsAlgClosed k] (hF : IsFunField k F) (V : HPlace k F) {a : F}
    (ha : a ∈ V.1) : ∃ c : k, V.1.valuation (a - algebraMap k F c) < 1 := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hne : ∀ c : k, V.1.valuation (a - algebraMap k F c) = 1 := fun c =>
    le_antisymm ((V.1.valuation_le_one_iff _).2 (V.1.sub_mem ha (V.2.1 c))) (hcon c)
  have hp : ∀ p : k[X], p ≠ 0 → V.1.valuation (aeval a p) = 1 := fun p hp0 =>
    CPDeg1_poly V hne _ p rfl hp0
  have htr : Transcendental k a := by
    intro ⟨p, hp0, hpa⟩
    have h1 := hp p hp0
    rw [hpa, map_zero] at h1
    exact zero_ne_one h1
  have hK : ∀ z : IntermediateField.adjoin k {a}, z ≠ 0 → V.1.valuation (z : F) = 1 := by
    intro z hz
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) (z : F)).1 z.2
    have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
    have hs : s ≠ 0 := by rintro rfl; rw [map_zero, div_zero] at hrs; exact hz' hrs
    have hr : r ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at hrs; exact hz' hrs
    rw [hrs, map_div₀, hp r hr, hp s hs, div_one]
  have hK1 : ∀ z : IntermediateField.adjoin k {a}, V.1.valuation (z : F) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · rw [hz]; simp
    · rw [hK z hz]
  have := CPDeg1_alg hF htr
  apply V.2.2
  refine eq_top_iff.2 fun y _ => ?_
  by_contra hy
  have hy1 : 1 < V.1.valuation y := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hy
  obtain ⟨P, hP0, hPy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin k {a}) y
  rw [aeval_eq_sum_range, Finset.sum_range_succ] at hPy
  have hlead : V.1.valuation (P.coeff P.natDegree • y ^ P.natDegree) =
      V.1.valuation y ^ P.natDegree := by
    rw [Algebra.smul_def, map_mul, map_pow]
    have h3 := hK (P.coeff P.natDegree) (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP0)
    change V.1.valuation ((P.coeff P.natDegree : IntermediateField.adjoin k {a}) : F) * _ = _
    rw [h3, one_mul]
  have hy0 : V.1.valuation y ≠ 0 := (lt_trans zero_lt_one hy1).ne'
  have hrest : V.1.valuation (∑ i ∈ Finset.range P.natDegree, P.coeff i • y ^ i) <
      V.1.valuation y ^ P.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0)
    intro i hi
    rw [Algebra.smul_def, map_mul, map_pow]
    have h4 : V.1.valuation ((P.coeff i : IntermediateField.adjoin k {a}) : F) ≤ 1 := hK1 _
    calc V.1.valuation (algebraMap (IntermediateField.adjoin k {a}) F (P.coeff i)) *
          V.1.valuation y ^ i ≤ V.1.valuation y ^ i := mul_le_of_le_one_left' h4
      _ < V.1.valuation y ^ P.natDegree := pow_lt_pow_right₀ hy1 (Finset.mem_range.1 hi)
  rw [← hlead] at hrest
  have h5 := Valuation.map_add_eq_of_lt_right V.1.valuation hrest
  rw [hPy, map_zero, hlead] at h5
  exact pow_ne_zero _ hy0 h5.symm

theorem CPDeg1_all : PlacesHaveDegreeOne.{u} := fun k F _ _ _ _ hF V => by
  unfold HPlace.deg
  set M := (V.max).comap V.ring.subtype
  have h1 : (1 : F) ∈ V.ring := V.1.one_mem
  have hv : (Submodule.Quotient.mk (⟨1, h1⟩ : V.ring) : V.ring ⧸ M) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ V.1.valuation 1 < 1
    rw [map_one]
    exact lt_irrefl 1
  refine (finrank_eq_one_iff_of_nonzero' _ hv).2 fun w => ?_
  induction w using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨c, hc⟩ := CPDeg1_value hF V (a := (a : F)) a.2
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    change V.1.valuation ((a : F) - c • (1 : F)) < 1
    rw [Algebra.smul_def, mul_one]
    exact hc

theorem CPDeg1_main : PlacesHaveDegreeOne.{0} := CPDeg1_all

end Deg1b

end V
end PadicSections
