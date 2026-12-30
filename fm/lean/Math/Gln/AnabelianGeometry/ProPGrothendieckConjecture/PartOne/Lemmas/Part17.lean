import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open Polynomial
open scoped Classical
section
variable {L F Γ : Type} [Field L] [Field F] [Algebra L F] [LinearOrderedCommGroupWithZero Γ]
theorem zd_two (w : Valuation F Γ) {ι : Type} (S : Finset ι) (T : ι → F) (h : ∑ i ∈ S, T i = 0) (i₁ : ι) (h₁ : i₁ ∈ S) (n₁ : T i₁ ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ w (T i) = w (T j) := by
  obtain ⟨i, hi, mx⟩ := S.exists_max_image (fun i => w (T i)) ⟨i₁, h₁⟩
  have ti : w (T i) ≠ 0 := fun o => (_root_.map_ne_zero w).2 n₁ (le_zero_iff.1 (o ▸ mx i₁ h₁))
  by_contra no
  push_neg at no
  have lt : w (∑ j ∈ S.erase i, T j) < w (T i) := w.map_sum_lt ti fun j hj =>
    lt_of_le_of_ne (mx j (Finset.mem_of_mem_erase hj)) fun e => no i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm e.symm
  rw [← Finset.add_sum_erase S T hi, add_eq_zero_iff_eq_neg] at h
  rw [h, Valuation.map_neg] at lt
  exact lt_irrefl _ lt
theorem zd_tor (w : Valuation F Γ) {y : F} (y0 : y ≠ 0) (al : IsAlgebraic L y) : ∃ n : ℕ, n ≠ 0 ∧ ∃ c : L, c ≠ 0 ∧ w y ^ n = w (algebraMap L F c) := by
  obtain ⟨q, q0, e⟩ := al
  rw [aeval_def, eval₂_eq_sum, sum_def] at e
  obtain ⟨i₁, h₁⟩ := nonempty_support_iff.2 q0
  obtain ⟨i, hi, j, hj, ne, E⟩ := zd_two w q.support _ e i₁ h₁ (mul_ne_zero ((_root_.map_ne_zero _).2 (mem_support_iff.1 h₁)) (pow_ne_zero _ y0))
  have wy : w y ≠ 0 := (_root_.map_ne_zero w).2 y0
  have key : ∀ i j : ℕ, i < j → q.coeff i ≠ 0 → q.coeff j ≠ 0 → w (algebraMap L F (q.coeff i) * y ^ i) = w (algebraMap L F (q.coeff j) * y ^ j) →
      ∃ n : ℕ, n ≠ 0 ∧ ∃ c : L, c ≠ 0 ∧ w y ^ n = w (algebraMap L F c) := fun i j lt ci cj E => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have wj : w (algebraMap L F (q.coeff (i + d + 1))) ≠ 0 := (_root_.map_ne_zero w).2 ((_root_.map_ne_zero _).2 cj)
    refine ⟨d + 1, Nat.succ_ne_zero d, q.coeff i / q.coeff (i + d + 1), div_ne_zero ci cj, ?_⟩
    rw [map_div₀, map_div₀, eq_div_iff wj]
    refine mul_right_cancel₀ (pow_ne_zero i wy) ?_
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc, pow_add] at E
    rw [E]
    ac_rfl
  rcases lt_or_gt_of_ne ne with o | o
  · exact key i j o (mem_support_iff.1 hi) (mem_support_iff.1 hj) E
  · exact key j i o (mem_support_iff.1 hj) (mem_support_iff.1 hi) E.symm
theorem zd_res {O κ : Type} [CommRing O] [Field κ] [IsAlgClosed κ] (W : ValuationSubring F) (r : O →+* κ) (sr : Function.Surjective r) (φ : O →+* IsLocalRing.ResidueField W)
    (kr : ∀ c, r c = 0 → φ c = 0) (h : ∀ (c : L) (hc : algebraMap L F c ∈ W), ∃ d, φ d = IsLocalRing.residue W ⟨_, hc⟩) {a : F} (ha : a ∈ W) (al : IsAlgebraic L a) :
    ∃ d, φ d = IsLocalRing.residue W ⟨a, ha⟩ := by
  let ψ : κ →+* IsLocalRing.ResidueField W := r.liftOfRightInverse _ (Function.rightInverse_surjInv sr) ⟨φ, fun c hc => RingHom.mem_ker.2 (kr c (RingHom.mem_ker.1 hc))⟩
  have hψ : ∀ c, ψ (r c) = φ c := fun c => r.liftOfRightInverse_comp_apply _ _ _ c
  obtain ⟨q, q0, e⟩ := al
  obtain ⟨i₀, h₀, mx⟩ := q.support.exists_max_image (fun i => W.valuation (algebraMap L F (q.coeff i))) (nonempty_support_iff.2 q0)
  have u0 : q.coeff i₀ ≠ 0 := mem_support_iff.1 h₀
  have hc : ∀ i, algebraMap L F (q.coeff i / q.coeff i₀) ∈ W := fun i => by
    rw [← W.valuation_le_one_iff, map_div₀, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    by_cases hi : i ∈ q.support
    · exact mx i hi
    · rw [notMem_support_iff.1 hi, map_zero, map_zero]; exact zero_le'
  choose d hd using fun i => h _ (hc i)
  let q' : κ[X] := ∑ i ∈ q.support, monomial i (r (d i))
  have e' : eval₂ ψ (IsLocalRing.residue W ⟨a, ha⟩) q' = 0 := by
    rw [eval₂_finset_sum]
    simp only [eval₂_monomial, hψ, hd, ← map_pow, ← map_mul, ← map_sum]
    rw [aeval_def, eval₂_eq_sum, sum_def] at e
    have z : (∑ i ∈ q.support, (⟨_, hc i⟩ : W) * (⟨a, ha⟩ : W) ^ i) = 0 := by
      refine W.subtype_injective ?_
      rw [map_sum, map_zero]
      have : ∀ i ∈ q.support, W.subtype ((⟨_, hc i⟩ : W) * (⟨a, ha⟩ : W) ^ i) = (algebraMap L F (q.coeff i₀))⁻¹ * (algebraMap L F (q.coeff i) * a ^ i) := fun i _ => by
        rw [map_mul, map_pow]
        show algebraMap L F (q.coeff i / q.coeff i₀) * a ^ i = _
        rw [map_div₀]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, e, mul_zero]
    rw [z, map_zero]
  have q'0 : q' ≠ 0 := fun o => by
    have c1 : q'.coeff i₀ = r (d i₀) := by
      simp only [q', finset_sum_coeff, coeff_monomial]
      rw [Finset.sum_ite_eq' q.support i₀, if_pos h₀]
    have h1 : ψ (r (d i₀)) = 1 := by
      rw [hψ, hd, ← map_one (IsLocalRing.residue W)]
      exact congrArg _ (Subtype.ext (show algebraMap L F (q.coeff i₀ / q.coeff i₀) = 1 by rw [div_self u0, map_one]))
    rw [← c1, o, coeff_zero, map_zero] at h1
    exact zero_ne_one h1
  letI := ψ.toAlgebra
  have al' : IsAlgebraic κ (IsLocalRing.residue W ⟨a, ha⟩) := ⟨q', q'0, e'⟩
  have hk : IsLocalRing.residue W ⟨a, ha⟩ ∈ (algebraMap κ (IsLocalRing.ResidueField W)).range := al'.isIntegral.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  obtain ⟨k, hk⟩ := hk
  obtain ⟨c, rfl⟩ := sr k
  exact ⟨c, (hψ c).symm.trans hk⟩
end
section
variable {K k : Type} [Field K] [Field k] {U A : ValuationSubring K} {R : U →+* k} {P : ValuationSubring k} (hP : ∀ a ∈ U, (residueExtendedByZero₂ U R a ∈ P ↔ a ∈ A)) (loc : IsLocalHom R) (l : A ≤ U)
include hP loc l
theorem zd_lt {z : K} (h : z ∈ U) : P.valuation (residueExtendedByZero₂ U R z) < 1 ↔ A.valuation z < 1 := by
  by_cases z0 : z = 0
  · rw [z0, extendedReduction_of_mem U.zero_mem, show (⟨0, U.zero_mem⟩ : U) = 0 from rfl, map_zero, map_zero, map_zero]
    exact iff_of_true zero_lt_one zero_lt_one
  rcases U.valuation_lt_one_or_eq_one ⟨z, h⟩ with q | q
  · have q' : U.valuation z < 1 := q
    have z1 : residueExtendedByZero₂ U R z = 0 := by
      rw [extendedReduction_of_mem h]
      by_contra o
      exact q.ne ((U.valuation_eq_one_iff _).1 (loc.map_nonunit _ (isUnit_iff_ne_zero.2 o)))
    rw [z1, map_zero]
    exact iff_of_true zero_lt_one ((valuation_lt_one_iff_inv_notMem A z0).2 fun i => (valuation_lt_one_iff_inv_notMem U z0).1 q' (l i))
  · have q' : U.valuation z = 1 := q
    rw [valuation_lt_one_iff_inv_notMem _ (residueExtendedByZero_ne_zero q'), ← residueExtendedByZero_inv q', hP _ ((valuation_eq_one_iff_mem_and_inv_mem₃ U z0).1 q').2, ← valuation_lt_one_iff_inv_notMem _ z0]
theorem uniformizer_of_residue_uniformizer {t : K} (h' : U.valuation t = 1) (u : P.valuation (residueExtendedByZero₂ U R t) < 1 ∧ ∀ y, P.valuation y < 1 → P.valuation y ≤ P.valuation (residueExtendedByZero₂ U R t)) :
    A.valuation t < 1 ∧ ∀ a, A.valuation a < 1 → A.valuation a ≤ A.valuation t := by
  have t0 : t ≠ 0 := fun o => by simp [o] at h'
  obtain ⟨tU, iU⟩ := (valuation_eq_one_iff_mem_and_inv_mem₃ U t0).1 h'
  refine ⟨(zd_lt hP loc l tU).1 u.1, fun a o => ?_⟩
  have aU : a ∈ U := l ((A.valuation_le_one_iff _).1 o.le)
  have q := u.2 _ ((zd_lt hP loc l aU).2 o)
  have : a * t⁻¹ ∈ A := by
    rw [← hP _ (U.mul_mem _ _ aU iU), residueExtendedByZero_mul aU iU, residueExtendedByZero_inv h', ← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ q zero_le'
  rw [← A.valuation_le_one_iff, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 t0))] at this
  exact this
end
section
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {v : AbsoluteValue F ℝ} {W : ValuationSubring F}
theorem zd_out (al : Algebra.IsAlgebraic L F) (P : CurveTowers.G.IsSpecialFibrePoint₂ p v W) : ∃ a : L, v a ≤ 1 ∧ (a : F) ∉ W := by
  by_contra no
  push_neg at no
  obtain ⟨a, va, aW⟩ := P.2.2.2
  have a0 : a ≠ 0 := fun o => aW (o ▸ W.zero_mem)
  obtain ⟨n, n0, c, c0, e⟩ := zd_tor (L := L) W.valuation a0 (al.isAlgebraic a)
  have c0' : algebraMap L F c ≠ 0 := (_root_.map_ne_zero _).2 c0
  have u : W.valuation (a ^ n / algebraMap L F c) = 1 := by rw [map_div₀, map_pow, e, div_self ((_root_.map_ne_zero _).2 c0')]
  have y := P.1 _ ((valuation_eq_one_iff_mem_and_inv_mem₃ W (div_ne_zero (pow_ne_zero _ a0) c0')).1 u).2
  rw [inv_div, map_div₀, map_pow, div_le_one₀ (pow_pos (v.pos a0) n)] at y
  have cW : algebraMap L F c ∈ W := no c (y.trans (pow_le_one₀ (v.nonneg _) va))
  rw [← W.valuation_le_one_iff, ← e] at cW
  exact aW ((W.valuation_le_one_iff _).1 ((pow_le_one_iff n0).1 cW))
end
end ProPGrothendieck.PlaceModelReduction.L
