import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ComponentReductionValues
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)

theorem exists_polynomial_of_mem_subring_closure {u x : F} (hx : x ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) :
    ∃ p : Polynomial b.O, x = p.eval₂ (ArtinSchreierPicard.up b.O) u := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨c, hc, rfl⟩
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C ⟨c, hc⟩, by simp [ArtinSchreierPicard.up]⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, by simp⟩
  | neg x _ hx => obtain ⟨p, rfl⟩ := hx; exact ⟨-p, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, by simp⟩


theorem valuation_root_le_of_monic_coeff_le (U : ValuationSubring F) {s : F} (p : Polynomial F) (hp : p.Monic) (hs : p.eval s = 0)
    (B : U.ValueGroup) (hB : 1 ≤ B) (hc : ∀ j < p.natDegree, U.valuation (p.coeff j) ≤ B) : U.valuation s ≤ B := by
  by_contra h
  push Not at h
  have h1 : 1 < U.valuation s := lt_of_le_of_lt hB h
  have hs0 : U.valuation s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h1)
  set d := p.natDegree with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    rw [this] at hs; simp at hs
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← hd, hp.coeff_natDegree, one_mul] at hs
  have he : s ^ d = -∑ j ∈ Finset.range d, p.coeff j * s ^ j := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
  have hlt : U.valuation (∑ j ∈ Finset.range d, p.coeff j * s ^ j) < U.valuation s ^ d := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hs0)
    intro j hj
    rw [Finset.mem_range] at hj
    rw [map_mul, map_pow]
    calc U.valuation (p.coeff j) * U.valuation s ^ j ≤ B * U.valuation s ^ j := mul_le_mul_of_nonneg_right (hc j hj) zero_le
      _ < U.valuation s * U.valuation s ^ j := mul_lt_mul_of_pos_right h (zero_lt_iff.2 (pow_ne_zero _ hs0))
      _ = U.valuation s ^ (j + 1) := by rw [pow_succ, mul_comm]
      _ ≤ U.valuation s ^ d := pow_le_pow_right₀ h1.le hj
  have := congrArg U.valuation he
  rw [Valuation.map_neg, map_pow] at this
  rw [this] at hlt
  exact lt_irrefl _ hlt

theorem exists_monic_of_mem_integralOverChart {u s : F} (hs : s ∈ IntegralOverChart b u) :
    ∃ p : Polynomial F, p.Monic ∧ p.eval s = 0 ∧ ∀ j, ∃ q : Polynomial b.O, p.coeff j = q.eval₂ (ArtinSchreierPicard.up b.O) u := by
  obtain ⟨p, hm, he⟩ := hs
  refine ⟨p.map (algebraMap _ F), hm.map _, by rwa [Polynomial.eval_map], fun j => ?_⟩
  rw [Polynomial.coeff_map]
  exact exists_polynomial_of_mem_subring_closure b (p.coeff j).2

theorem valuation_integer_const_le_one (U : ValuationSubring F) (hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ U) (c : b.O) :
    U.valuation (ArtinSchreierPicard.up b.O c) ≤ 1 := (U.valuation_le_one_iff _).2 (hO _ c.2)

theorem exists_valuation_le_pow_of_integralOverChart {u s : F} (hs : s ∈ IntegralOverChart b u) : ∃ D : ℕ, ∀ U : ValuationSubring F,
    (∀ c ∈ b.O, algebraMap Ω F c ∈ U) → u ∉ U → U.valuation s ≤ U.valuation u ^ D := by
  obtain ⟨p, hm, he, hq⟩ := exists_monic_of_mem_integralOverChart b hs
  choose q hq using hq
  refine ⟨(Finset.range p.natDegree).sup fun j => (q j).natDegree, fun U hO hu => ?_⟩
  have hu1 : 1 < U.valuation u := by
    rw [← not_le]; exact fun h => hu ((U.valuation_le_one_iff u).1 h)
  apply valuation_root_le_of_monic_coeff_le U p hm he _ (one_le_pow₀ hu1.le)
  intro j hj
  rw [hq j, Polynomial.eval₂_eq_sum_range]
  apply Valuation.map_sum_le
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul, map_pow]
  have hk' : k ≤ (Finset.range p.natDegree).sup fun j => (q j).natDegree :=
    le_trans (Nat.lt_succ_iff.1 hk) (Finset.le_sup (f := fun j => (q j).natDegree) (Finset.mem_range.2 hj))
  calc U.valuation (ArtinSchreierPicard.up b.O ((q j).coeff k)) * U.valuation u ^ k ≤ 1 * U.valuation u ^ k :=
        mul_le_mul_of_nonneg_right (valuation_integer_const_le_one b U hO _) zero_le
    _ = U.valuation u ^ k := one_mul _
    _ ≤ _ := pow_le_pow_right₀ hu1.le hk'

theorem mem_valuationSubring_of_integralOverChart {u s : F} (hs : s ∈ IntegralOverChart b u) (U : ValuationSubring F) (hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ U)
    (hu : u ∈ U) : s ∈ U := by
  obtain ⟨p, hm, he, hq⟩ := exists_monic_of_mem_integralOverChart b hs
  apply (U.valuation_le_one_iff s).1
  apply valuation_root_le_of_monic_coeff_le U p hm he 1 le_rfl
  intro j _
  obtain ⟨q, hq⟩ := hq j
  rw [hq, Polynomial.eval₂_eq_sum_range]
  apply Valuation.map_sum_le
  intro k _
  rw [map_mul, map_pow]
  exact mul_le_one' (valuation_integer_const_le_one b U hO _) (pow_le_one₀ zero_le ((U.valuation_le_one_iff _).2 hu))

theorem valuation_pow_sub_pow_lt_one₅ (U : ValuationSubring F) {x y : F} (hx : x ∈ U) (hy : y ∈ U) (h : U.valuation (x - y) < 1) (n : ℕ) :
    U.valuation (x ^ n - y ^ n) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have h1 : U.valuation (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ 1 :=
    (U.valuation_le_one_iff _).2 (U.toSubring.sum_mem fun i _ => U.mul_mem _ _ (U.pow_mem hx _) (U.pow_mem hy _))
  calc _ ≤ 1 * U.valuation (x - y) := mul_le_mul_of_nonneg_right h1 zero_le
    _ < 1 := by rwa [one_mul]

theorem valuation_eval_sub_const_eval_lt_one (U : ValuationSubring F) (hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ U) {u : F} (hu : u ∈ U) (c : b.O)
    (hc : U.valuation (u - ArtinSchreierPicard.up b.O c) < 1) (q : Polynomial b.O) :
    U.valuation (q.eval₂ (ArtinSchreierPicard.up b.O) u - ArtinSchreierPicard.up b.O (q.eval c)) < 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, Polynomial.eval_add, map_add, add_sub_add_comm]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hp hq)
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, Polynomial.eval_monomial, map_mul, map_pow, ← mul_sub, map_mul]
    calc _ ≤ 1 * U.valuation (u ^ n - ArtinSchreierPicard.up b.O c ^ n) := mul_le_mul_of_nonneg_right (valuation_integer_const_le_one b U hO a) zero_le
      _ < 1 := by rw [one_mul]; exact valuation_pow_sub_pow_lt_one₅ U hu (hO _ c.2) hc n

theorem exists_valuation_sub_const_lt_one₃ [IsAlgClosed Ω] {u s : F} (hs : s ∈ IntegralOverChart b u) (U : ValuationSubring F)
    (hO : ∀ c ∈ b.O, algebraMap Ω F c ∈ U) (hu : u ∈ U) (c : b.O) (hc : U.valuation (u - ArtinSchreierPicard.up b.O c) < 1) :
    ∃ d : b.O, U.valuation (s - ArtinSchreierPicard.up b.O d) < 1 := by
  obtain ⟨p, hm, he, hq⟩ := exists_monic_of_mem_integralOverChart b hs
  choose q hq using hq
  have hs1 : s ∈ U := mem_valuationSubring_of_integralOverChart b hs U hO hu
  set d := p.natDegree with hd
  set Q : Polynomial b.O := Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.monomial j ((q j).eval c) with hQ
  have hdeg : (∑ j ∈ Finset.range d, Polynomial.monomial j ((q j).eval c)).degree < d :=
    lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j hj =>
      lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj)))
  have hQm : Q.Monic := Polynomial.monic_X_pow_add hdeg
  have hp' : p.eval s = s ^ d + ∑ j ∈ Finset.range d, p.coeff j * s ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, ← hd, hm.coeff_natDegree, one_mul, add_comm]
  have hQv : U.valuation ((Q.map (ArtinSchreierPicard.up b.O)).eval s) < 1 := by
    have e1 : (Q.map (ArtinSchreierPicard.up b.O)).eval s = (Q.map (ArtinSchreierPicard.up b.O)).eval s - p.eval s := by rw [he, sub_zero]
    have e2 : (Q.map (ArtinSchreierPicard.up b.O)).eval s - p.eval s =
        ∑ j ∈ Finset.range d, (ArtinSchreierPicard.up b.O ((q j).eval c) - (q j).eval₂ (ArtinSchreierPicard.up b.O) u) * s ^ j := by
      rw [hp']
      simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
        Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hq j, sub_mul]
    rw [e1, e2]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro j _
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    calc _ ≤ U.valuation ((q j).eval₂ (ArtinSchreierPicard.up b.O) u - ArtinSchreierPicard.up b.O ((q j).eval c)) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le ((U.valuation_le_one_iff _).2 hs1)) zero_le
      _ < 1 := by rw [mul_one]; exact valuation_eval_sub_const_eval_lt_one b U hO hu c hc (q j)
  set f := Q.map b.O.subtype with hf
  have hspl : f = (f.roots.map (fun z => Polynomial.X - Polynomial.C z)).prod :=
    (IsAlgClosed.splits f).eq_prod_roots_of_monic (hQm.map _)
  have hev : (Q.map (ArtinSchreierPicard.up b.O)).eval s = (f.roots.map (fun z => s - algebraMap Ω F z)).prod := by
    have e : Q.map (ArtinSchreierPicard.up b.O) = f.map (algebraMap Ω F) := by rw [hf, Polynomial.map_map]; rfl
    rw [e, congrArg (Polynomial.map (algebraMap Ω F)) hspl, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
  have hroot : ∀ z ∈ f.roots, z ∈ b.O := by
    intro z hz
    have hz0 : f.eval z = 0 := (Polynomial.mem_roots (hQm.map _).ne_zero).1 hz
    apply (b.O.valuation_le_one_iff z).1
    apply valuation_root_le_of_monic_coeff_le b.O f (hQm.map _) hz0 1 le_rfl
    intro j _
    rw [hf, Polynomial.coeff_map]
    exact (b.O.valuation_le_one_iff _).2 (Q.coeff j).2
  by_contra hno
  push Not at hno
  have h1 : 1 ≤ U.valuation ((Q.map (ArtinSchreierPicard.up b.O)).eval s) := by
    rw [hev, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_of_one_le
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact hno ⟨z, hroot z hz⟩
  exact absurd hQv (not_lt.2 h1)

end ComponentReductionValues
end PadicSections.G.LocalCurveModels
