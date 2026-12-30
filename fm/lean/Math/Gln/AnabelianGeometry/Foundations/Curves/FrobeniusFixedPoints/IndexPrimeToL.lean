import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionRank

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels

private theorem geom_sum_ne_zero_of_charP {k : Type} [Field k] (l : ℕ) [CharP k l] (D t : ℕ) (b : k) (hb : b = 0 ∨ b ^ D = 1) :
    ∑ i ∈ Finset.range (1 + l * D * t), b ^ i ≠ 0 := by
  rcases hb with rfl | hb
  · rw [add_comm, Finset.sum_range_succ']
    simp
  · by_cases h1 : b = 1
    · subst h1
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      rw [CharP.cast_eq_zero k l]
      simp
    · intro h0
      have h := geom_sum_mul b (1 + l * D * t)
      rw [show 1 + l * D * t = 1 + D * (l * t) by ring] at h h0
      rw [h0, zero_mul, pow_add, pow_one, pow_mul, hb, one_pow, mul_one] at h
      exact h1 (sub_eq_zero.1 h.symm)

theorem exists_not_dvd_prod_geom_sum_roots (l : ℕ) (hl : l.Prime) (P : Polynomial ℤ) (hP : P.Monic) :
    ∃ L : ℕ, 0 < L ∧ ∀ (m t R : ℕ), (R : ℂ) = ((P.map (Int.castRingHom ℂ)).roots.map
      (fun α => ∑ i ∈ Finset.range (1 + L * t), (α ^ m) ^ i)).prod → ¬ l ∣ R := by
  have hF : Fact l.Prime := ⟨hl⟩
  set rts := (P.map (Int.castRingHom ℂ)).roots with hrts
  have hint : ∀ α ∈ rts, IsIntegral ℤ α := by
    intro α hα
    refine ⟨P, hP, ?_⟩
    have h0 : P.map (Int.castRingHom ℂ) ≠ 0 := (hP.map _).ne_zero
    have := (Polynomial.mem_roots h0).1 hα
    rw [Polynomial.IsRoot, Polynomial.eval_map] at this
    rw [algebraMap_int_eq]
    exact this
  let O := integralClosure ℤ ℂ
  have hmax : (Ideal.span {(l : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime l
  have hker : RingHom.ker (algebraMap ℤ O) ≤ Ideal.span {(l : ℤ)} := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h2 : ((algebraMap ℤ O x : O) : ℂ) = 0 := by rw [hx]; rfl
    have h3 : (x : ℂ) = 0 := by simpa using h2
    rw [Int.cast_eq_zero.1 h3]
    exact Ideal.zero_mem _
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) _ hker
  let k := O ⧸ Q
  let _ : Field k := Ideal.Quotient.field Q
  have hch : CharP k l := by
    refine ⟨fun n => ?_⟩
    rw [show ((n : ℕ) : k) = Ideal.Quotient.mk Q (algebraMap ℤ O (n : ℤ)) by simp,
      Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hQc, Ideal.mem_span_singleton]
    exact Int.natCast_dvd_natCast
  let π := Ideal.Quotient.mk Q
  let ι : {α // α ∈ rts} → O := fun α => ⟨α.1, hint α.1 α.2⟩
  have hfin : ∀ α : {α // α ∈ rts}, ∃ n : ℕ, 1 ≤ n ∧ (π (ι α)) ^ (l ^ n) = π (ι α) := fun α =>
    PadicSections.G.ArtinSchreierPicard.exists_pow_prime_pow_eq_self_of_isIntegral l (π (ι α)) ((integralClosure.isIntegral (ι α)).map (Ideal.Quotient.mkₐ ℤ Q))
  choose n hn1 hn using hfin
  let N : ℕ := ∏ α, n α
  have hN1 : 1 ≤ N := Finset.one_le_prod' (fun α _ => hn1 α)
  have hpowN : ∀ α, (π (ι α)) ^ (l ^ N) = π (ι α) := by
    intro α
    obtain ⟨c, hc⟩ : n α ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ α)
    rw [hc]
    clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hn α]
  let D : ℕ := l ^ N - 1
  have hD : ∀ α, π (ι α) = 0 ∨ (π (ι α)) ^ D = 1 := by
    intro α
    by_cases h0 : π (ι α) = 0
    · exact Or.inl h0
    · right
      have h1 : 1 ≤ l ^ N := Nat.one_le_pow _ _ hl.pos
      have h2 := hpowN α
      rw [show l ^ N = D + 1 by omega, pow_succ] at h2
      exact mul_left_cancel₀ h0 (by rw [mul_comm, h2, mul_one])
  refine ⟨l * D, ?_, ?_⟩
  · have : 2 ≤ l ^ N := le_trans hl.two_le (Nat.le_self_pow (by omega) _)
    exact Nat.mul_pos hl.pos (by omega)
  intro m t R hR hlR
  let g : {α // α ∈ rts} → O := fun α => ∑ i ∈ Finset.range (1 + l * D * t), (ι α ^ m) ^ i
  have hprod : O.val (rts.attach.map g).prod =
      (rts.map (fun α => ∑ i ∈ Finset.range (1 + l * D * t), (α ^ m) ^ i)).prod := by
    rw [map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val rts, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro α _
    simp only [Function.comp_apply, g, map_sum, map_pow]
    rfl
  have hRO : ((R : ℤ) : O) = (rts.attach.map g).prod := by
    apply Subtype.ext
    rw [show (((rts.attach.map g).prod : O) : ℂ) = O.val (rts.attach.map g).prod from rfl, hprod, ← hR]
    simp
  have hmem : (rts.attach.map g).prod ∈ Q := by
    have h1 : (R : ℤ) ∈ Ideal.comap (algebraMap ℤ O) Q := by
      rw [hQc, Ideal.mem_span_singleton]
      exact Int.natCast_dvd_natCast.2 hlR
    rw [Ideal.mem_comap, algebraMap_int_eq, eq_intCast, hRO] at h1
    exact h1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem
  change π _ = 0 at hmem
  rw [map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmem
  obtain ⟨α, -, hα⟩ := hmem
  simp only [Function.comp_apply, g, map_sum, map_pow] at hα
  have hb : (π (ι α)) ^ m = 0 ∨ ((π (ι α)) ^ m) ^ D = 1 := by
    rcases hD α with h | h
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · right; rw [hm]; simp
      · left; rw [h]; exact zero_pow (by omega)
    · right; rw [← pow_mul, mul_comm, pow_mul, h, one_pow]
  exact geom_sum_ne_zero_of_charP l D t _ hb hα

end PadicSections.G.LocalCurveModels
