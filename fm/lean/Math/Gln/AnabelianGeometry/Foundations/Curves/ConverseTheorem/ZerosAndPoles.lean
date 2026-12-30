import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusDifferenceZeros.ZeroBound

noncomputable section

namespace PadicSections
namespace G
namespace CapCntZ

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem div_exists (hF : IsFunField ka K) {f : K} (hf : f ≠ 0) :
    ∃ D : HDiv ka K, IsDivOf ka K f D := by
  classical
  choose t ht hn using fun V => (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).1
  choose n hnV using fun V => hn V f hf
  have hval1 : ∀ V : HPlace ka K, V.1.valuation f = 1 → n V = 0 := by
    intro V h1
    have e : V.1.valuation (t V) ^ (n V) = V.1.valuation (t V) ^ (0 : ℤ) := by
      rw [zpow_zero, ← h1, hnV V]
    exact PadicSections.K.HyperellipticPrincipalDivisors.unif_zpow_inj V (ht V) e
  have hsupp : {V | n V ≠ 0} ⊆ {V : HPlace ka K | V.1.valuation f < 1} ∪
      {V : HPlace ka K | V.1.valuation f⁻¹ < 1} := by
    intro V hV
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
    apply hV
    apply hval1
    refine le_antisymm ?_ hc.1
    by_contra h
    have h' : 1 < V.1.valuation f := lt_of_not_ge h
    have := one_lt_mul_of_lt_of_le' h' hc.2
    rw [← map_mul, mul_inv_cancel₀ hf, map_one] at this
    exact lt_irrefl _ this
  have hfin : (Function.support n).Finite := by
    by_cases halg : IsAlgebraic ka f
    · obtain ⟨c, rfl⟩ := hF.2.2 f halg
      have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
      refine Set.finite_empty.subset ?_
      intro V hV
      refine hV (hval1 V ?_)
      have h1 := V.2.1 c
      have h2 := V.2.1 c⁻¹
      have hu : IsUnit (⟨algebraMap ka K c, h1⟩ : V.1) :=
        IsUnit.of_mul_eq_one ⟨algebraMap ka K c⁻¹, h2⟩
          (Subtype.ext (by simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]; rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
      exact (V.1.valuation_eq_one_iff _).mp hu
    · have hxi : Transcendental ka f⁻¹ := fun h => halg (IsAlgebraic.inv_iff.1 h)
      exact ((finite_zeros_of_transcendental hF halg).union (finite_zeros_of_transcendental hF hxi)).subset hsupp
  refine ⟨Finsupp.ofSupportFinite n hfin, fun V s hs => ?_⟩
  rw [Finsupp.ofSupportFinite_coe, hnV V, valuation_eq_of_isUnif₂₀ (ht V) hs]

theorem poles (hF : IsFunField ka K) (x : K) : ∃ P : HDiv ka K, 0 ≤ P ∧ InL P x := by
  by_cases hx : x = 0
  · exact ⟨0, le_rfl, fun V t _ => by rw [hx, map_zero]; exact zero_le⟩
  obtain ⟨D, hD⟩ := div_exists hF hx
  refine ⟨Finsupp.mapRange (fun n => max (-n) 0) (by simp) D, ?_, fun V t ht => ?_⟩
  · rw [Finsupp.le_def]; intro V; rw [Finsupp.mapRange_apply]; simp
  · rw [hD V t ht, Finsupp.mapRange_apply,
      zpow_le_zpow_iff_right_of_lt_one₀ (lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm) ht.1]
    omega

theorem degNonneg (D : HDiv ka K) (h : 0 ≤ D) : 0 ≤ D.deg :=
  Finsupp.sum_nonneg fun V _ => mul_nonneg (Finsupp.le_def.1 h V) (Nat.cast_nonneg _)

end CapCntZ
end G
end PadicSections

namespace PadicSections
namespace G
namespace CapCntZ

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem count (hF : IsFunField ka K) {w : K} (hw : w ≠ 0) {A : HDiv ka K} (hA0 : 0 ≤ A)
    (hA : InL A w) : ∃ Z : Finset (HPlace ka K),
      (∀ V : HPlace ka K, V.1.valuation w < 1 → V ∈ Z) ∧ (Z.card : ℤ) ≤ A.deg := by
  classical
  obtain ⟨D, hD⟩ := div_exists hF hw
  let Z := D.support.filter (fun V => 0 < D V)
  have hlow : ∀ V : HPlace ka K, -(A V) ≤ D V := by
    intro V
    obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
    have := hA V t ht
    rw [hD V t ht, zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1] at this
    exact this
  refine ⟨Z, fun V hV => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₃ hF V
    have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
    have hpos : 0 < D V := by
      rw [hD V t ht, ← zpow_zero (V.1.valuation t),
        zpow_lt_zpow_iff_right_of_lt_one₀ h0 ht.1] at hV
      exact hV
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hpos.ne', hpos⟩
  · let E : HDiv ka K := ∑ V ∈ Z, Finsupp.single V 1
    have hEV : ∀ V, E V = if V ∈ Z then 1 else 0 := by
      intro V
      simp only [E, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
    have hdegE : (Z.card : ℤ) ≤ E.deg := by
      have : E.deg = ∑ V ∈ Z, (V.deg : ℤ) := by
        show degHom ka K E = _
        simp only [E, map_sum]
        refine Finset.sum_congr rfl fun V _ => ?_
        show HDiv.deg (Finsupp.single V (1 : ℤ)) = _
        rw [divisor_deg_single₈, one_mul]
      rw [this, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun V _ => ?_
      exact_mod_cast (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V).2
    have hle : 0 ≤ D + A - E := by
      rw [Finsupp.le_def]; intro V
      rw [Finsupp.sub_apply, Finsupp.add_apply, hEV]
      have h1 := hlow V
      have h2 : 0 ≤ A V := Finsupp.le_def.1 hA0 V
      split_ifs with hV
      · have := (Finset.mem_filter.mp hV).2
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have h3 := degNonneg _ hle
    have h4 : (D + A - E).deg = D.deg + A.deg - E.deg := by
      have := divisor_deg_add₁₅ (D + A - E) E
      rw [sub_add_cancel, divisor_deg_add₁₅] at this
      omega
    have h5 := deg_nonpos_of_isDivOf hF hw hD
    omega

theorem inL_mono {A B : HDiv ka K} (h : A ≤ B) {x : K} (hx : InL A x) : InL B x := by
  intro V t ht
  have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
  refine (hx V t ht).trans ?_
  rw [zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1]
  have := Finsupp.le_def.1 h V
  omega

theorem inL_mul {A B : HDiv ka K} {x y : K} (hx : InL A x) (hy : InL B y) : InL (A + B) (x * y) := by
  intro V t ht
  have h0 : 0 < V.1.valuation t := lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0.ne']
  exact mul_le_mul' (hx V t ht) (hy V t ht)

theorem inL_add {A : HDiv ka K} {x y : K} (hx : InL A x) (hy : InL A y) : InL A (x + y) := by
  intro V t ht
  exact (Valuation.map_add _ _ _).trans (max_le (hx V t ht) (hy V t ht))

theorem inL_one : InL (0 : HDiv ka K) 1 := by
  intro V t ht
  simp

theorem inL_pow {A : HDiv ka K} {x : K} (hx : InL A x) (n : ℕ) : InL (n • A) (x ^ n) := by
  induction n with
  | zero => simpa using (inL_one (ka := ka) (K := K))
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact inL_mul ih hx

theorem inL_sum {ι : Type} (s : Finset ι) {A : HDiv ka K} (f : ι → K) (h : ∀ i ∈ s, InL A (f i)) :
    InL A (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro V t ht
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inL_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem inL_prod {ι : Type} (s : Finset ι) (A : ι → HDiv ka K) (f : ι → K) (h : ∀ i ∈ s, InL (A i) (f i)) :
    InL (∑ i ∈ s, A i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inL_one (ka := ka) (K := K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact inL_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem inL_mvPolynomial_eval {R : Type} [CommSemiring R] (φ : R →+* K)
    (hφ : ∀ (c : R) (V : HPlace ka K), V.1.valuation (φ c) ≤ 1) {r : ℕ} (w : Fin r → K)
    (A : Fin r → HDiv ka K) (hA0 : ∀ i, 0 ≤ A i) (hA : ∀ i, InL (A i) (w i))
    (P : MvPolynomial (Fin r) R) :
    InL (P.totalDegree • ∑ i, A i) (MvPolynomial.eval₂ φ w P) := by
  classical
  rw [MvPolynomial.eval₂_eq']
  refine inL_sum _ _ (fun m hm => ?_)
  have hc : InL (0 : HDiv ka K) (φ (P.coeff m)) := by
    intro V t ht
    simpa using hφ (P.coeff m) V
  have hmon : InL (∑ i, m i • A i) (∏ i, w i ^ m i) :=
    inL_prod _ _ _ fun i _ => inL_pow (hA i) (m i)
  have := inL_mul hc hmon
  rw [zero_add] at this
  refine inL_mono ?_ this
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmi : m i ≤ P.totalDegree := by
    have h1 : m i ≤ m.sum fun _ e => e := by
      by_cases hi : m i = 0
      · rw [hi]; exact Nat.zero_le _
      · exact Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hi)
    exact h1.trans (MvPolynomial.le_totalDegree hm)
  exact nsmul_le_nsmul_left (hA0 i) hmi

end CapCntZ
end G
end PadicSections
