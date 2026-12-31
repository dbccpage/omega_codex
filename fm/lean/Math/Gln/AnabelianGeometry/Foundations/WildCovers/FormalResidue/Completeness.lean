import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.GeometricStages

namespace PadicSections
namespace Y

open PowerSeries in
theorem mem_span_singleton_pow_smul_top_iff {O : Type*} [CommRing O] (π : O) (n : ℕ) (x : O) :
    x ∈ ((Ideal.span {π}) ^ n • ⊤ : Submodule O O) ↔ x ∈ Ideal.span {π ^ n} := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

end Y

open Y in
theorem binomialUnitSeriesValue_holds : PadicSections.Y.BinomialUnitSeriesValue := by
  intro O _ _ π w₁ ε hε
  rcases hε with rfl | rfl
  · have he : OneAddXSignPow (O := O) 1 = 1 + PowerSeries.X := by simp [OneAddXSignPow]
    refine ⟨?_, ?_, ?_⟩
    · rw [he]; simp
    · rw [he]; simp
    · intro _ _ hw
      refine ⟨1 + w₁, ?_, ?_⟩
      · intro M
        refine ⟨2, fun N hN => ?_⟩
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
        rw [he, map_add, PowerSeries.trunc_X, show k + 2 = (k + 1) + 1 from rfl,
          PowerSeries.trunc_one]
        simp
      · intro h; apply hw; linear_combination h
  · have he : OneAddXSignPow (O := O) (-1) = PowerSeries.mk fun i => (-1 : O) ^ i := by
      simp [OneAddXSignPow]
    refine ⟨?_, ?_, ?_⟩
    · rw [he]
      ext n
      rcases n with _ | k
      · simp [add_mul]
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
        simp
      · simp [add_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, pow_succ]
        ring
    · rw [he]; simp
    · intro hC hw0 hw
      have heval : ∀ N : ℕ, (PowerSeries.trunc N (OneAddXSignPow (O := O) (-1))).eval w₁ =
          ∑ i ∈ Finset.range N, (-w₁) ^ i := by
        intro N
        rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range, he]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [PowerSeries.coeff_mk, RingHom.id_apply, ← mul_pow, neg_one_mul]
      have hpw : ∀ m : ℕ, (-w₁) ^ m ∈ Ideal.span {π ^ m} := by
        intro m
        rw [← Ideal.span_singleton_pow]
        exact Ideal.pow_mem_pow (neg_mem hw0) m
      have hf : ∀ {m n : ℕ}, m ≤ n →
          (∑ i ∈ Finset.range m, (-w₁) ^ i) ≡ (∑ i ∈ Finset.range n, (-w₁) ^ i)
            [SMOD ((Ideal.span {π}) ^ m • ⊤ : Submodule O O)] := by
        intro m n hmn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        rw [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff, Finset.sum_range_add]
        have : ∑ x ∈ Finset.range k, (-w₁) ^ (m + x) =
            (-w₁) ^ m * ∑ x ∈ Finset.range k, (-w₁) ^ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => pow_add _ _ _)
        rw [this, sub_add_cancel_left]
        exact neg_mem (Ideal.mul_mem_right _ _ (hpw m))
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {π})
        (fun N => ∑ i ∈ Finset.range N, (-w₁) ^ i) hf
      have hL' : ∀ n : ℕ, (∑ i ∈ Finset.range n, (-w₁) ^ i) - L ∈ Ideal.span {π ^ n} := by
        intro n
        have := hL n
        rwa [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff] at this
      refine ⟨L, ?_, ?_⟩
      · intro M
        refine ⟨M, fun N hN => ?_⟩
        rw [heval]
        have h1 : Ideal.span {π ^ N} ≤ Ideal.span {π ^ M} := by
          rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
          exact Ideal.pow_le_pow_right hN
        have := h1 (hL' N)
        rw [← neg_sub]; exact neg_mem this
      · intro h1
        apply hw
        refine IsHausdorff.haus' (I := Ideal.span {π}) w₁ (fun n => ?_)
        rw [SModEq.sub_mem, sub_zero, mem_span_singleton_pow_smul_top_iff]
        have key : w₁ = -((1 + w₁) * ((∑ i ∈ Finset.range n, (-w₁) ^ i) - L)) - (-w₁) ^ n := by
          rw [h1]
          have := mul_neg_geom_sum (-w₁) n
          linear_combination this
        rw [key]
        exact sub_mem (neg_mem (Ideal.mul_mem_left _ _ (hL' n))) (hpw n)

namespace Y

theorem norm_le_iff' {q : ℕ} [Fact q.Prime] (x y : ℂ_[q]) :
    ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  rw [PadicComplex.norm_eq_norm, PadicComplex.norm_eq_norm, Valuation.norm_def,
    Valuation.norm_def, NNReal.coe_le_coe, (Valuation.RankOne.strictMono _).le_iff_le,
    Valuation.restrict_le_iff]

theorem padicComplexInt_dvd_iff_norm_le {q : ℕ} [Fact q.Prime] (a b : PadicComplexInt q) :
    a ∣ b ↔ ‖(b : ℂ_[q])‖ ≤ ‖(a : ℂ_[q])‖ := by
  rw [(PadicComplexInt.integers q).dvd_iff_le, norm_le_iff']
  rfl

theorem norm_le_one' {q : ℕ} [Fact q.Prime] (a : PadicComplexInt q) :
    ‖(a : ℂ_[q])‖ ≤ 1 := by
  have h := (padicComplexInt_dvd_iff_norm_le 1 a).1 (one_dvd a)
  simpa using h

theorem mem_padicComplexInt_iff_norm_le_one₂ {q : ℕ} [Fact q.Prime] (x : ℂ_[q]) :
    x ∈ PadicComplexInt q ↔ ‖x‖ ≤ 1 := by
  rw [← norm_one (α := ℂ_[q]), norm_le_iff', map_one]
  rfl

end Y

open Y in
theorem padicComplexInt_isAdicComplete : PadicSections.Y.PadicComplexIntAdicComplete := by
  intro q _ π hπ0 hπu
  have hπ0' : (π : ℂ_[q]) ≠ 0 := by
    intro h; exact hπ0 (Subtype.ext h)
  have hr0 : 0 < ‖(π : ℂ_[q])‖ := norm_pos_iff.2 hπ0'
  have hr1 : ‖(π : ℂ_[q])‖ < 1 := by
    refine lt_of_le_of_ne (norm_le_one' π) (fun h => hπu ?_)
    refine isUnit_of_dvd_one ((padicComplexInt_dvd_iff_norm_le π 1).2 ?_)
    rw [h]; simp
  have mem_pow : ∀ (n : ℕ) (x : PadicComplexInt q),
      x ∈ ((Ideal.span {π}) ^ n • ⊤ : Submodule (PadicComplexInt q) (PadicComplexInt q)) ↔
        ‖(x : ℂ_[q])‖ ≤ ‖(π : ℂ_[q])‖ ^ n := by
    intro n x
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      padicComplexInt_dvd_iff_norm_le]
    simp [norm_pow]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    by_contra hne
    have hpos : 0 < ‖(x : ℂ_[q])‖ := norm_pos_iff.2 (fun h => hne (Subtype.ext h))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hr1
    have := (mem_pow n x).1 (by simpa [SModEq.sub_mem] using hx n)
    linarith
  · intro f hf
    have hd : ∀ m n : ℕ, m ≤ n →
        ‖((f m : PadicComplexInt q) : ℂ_[q]) - (f n : ℂ_[q])‖ ≤ ‖(π : ℂ_[q])‖ ^ m := by
      intro m n hmn
      have := (mem_pow m (f m - f n)).1 ((SModEq.sub_mem).1 (hf hmn))
      simpa using this
    have hc : CauchySeq (fun n => ((f n : PadicComplexInt q) : ℂ_[q])) := by
      refine cauchySeq_of_le_geometric ‖(π : ℂ_[q])‖ 1 hr1 (fun n => ?_)
      rw [dist_eq_norm]; simpa using hd n (n + 1) (Nat.le_succ n)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hb : ∀ n : ℕ, ‖((f n : PadicComplexInt q) : ℂ_[q]) - L‖ ≤ ‖(π : ℂ_[q])‖ ^ n := by
      intro n
      refine le_of_tendsto ((tendsto_const_nhds.sub hL).norm) ?_
      exact Filter.eventually_atTop.2 ⟨n, fun m hm => hd n m hm⟩
    have hLm : L ∈ PadicComplexInt q := by
      rw [mem_padicComplexInt_iff_norm_le_one₂]
      have h1 := IsUltrametricDist.norm_add_le_max ((f 0 : PadicComplexInt q) : ℂ_[q])
        (L - (f 0 : ℂ_[q]))
      rw [add_sub_cancel] at h1
      refine h1.trans (max_le (norm_le_one' _) ?_)
      rw [norm_sub_rev]; simpa using hb 0
    refine ⟨⟨L, hLm⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_pow]
    simpa using hb n

end PadicSections
