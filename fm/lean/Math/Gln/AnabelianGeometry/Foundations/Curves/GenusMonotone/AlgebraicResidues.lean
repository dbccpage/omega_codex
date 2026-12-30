import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerDefs

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem mem_range_of_eval2_eq_zero_of_isAlgClosed {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] (φ : κ →+* F) (R : κ[X])
    (hR : R ≠ 0) (x : F) (hx : R.eval₂ φ x = 0) : ∃ a, φ a = x := by
  classical
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))
  rw [← h, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map] at hx
  rcases mul_eq_zero.1 hx with h0 | h0
  · exact absurd ((map_eq_zero φ).1 h0) (leadingCoeff_ne_zero.2 hR)
  · obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
    simp only [Function.comp, eval₂_sub, eval₂_X, eval₂_C] at hy0
    exact ⟨y, (sub_eq_zero.1 hy0).symm⟩

theorem valuation_lt_one_iff_mem_and_imp_inv_notMem {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x ≠ 0 → x⁻¹ ∉ A) := by
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff _).1 h.le, fun hx hi => ?_⟩
    have h1 := (A.valuation_le_one_iff _).2 hi
    rw [map_inv₀] at h1
    have hne : A.valuation x ≠ 0 := by rwa [Ne, Valuation.zero_iff]
    have h2 := mul_le_mul' (le_refl (A.valuation x)) h1
    rw [mul_inv_cancel₀ hne, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 h) (lt_irrefl _)
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · rw [hx, map_zero]; exact zero_lt_one
    have hle := (A.valuation_le_one_iff _).2 h1
    refine lt_of_le_of_ne hle (fun he => h2 hx ((A.valuation_le_one_iff _).1 ?_))
    rw [map_inv₀, he, inv_one]

theorem valuation_comap_lt_one_iff_map₂ {F E : Type} [Field F] [Field E] (f : F →+* E) (W : ValuationSubring E)
    (x : F) : (W.comap f).valuation x < 1 ↔ W.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_imp_inv_notMem, valuation_lt_one_iff_mem_and_imp_inv_notMem]
  simp only [ValuationSubring.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem exists_const_residue_of_isAlgebraic {k₁ L M : Type} [Field k₁] [Field L] [Field M] [Algebra k₁ L] [Algebra L M]
    (O : ValuationSubring k₁) [IsAlgClosed (IsLocalRing.ResidueField O)] (W : ValuationSubring M)
    (hov : valuationLiesOverAlong ((algebraMap L M).comp (algebraMap k₁ L)) O W)
    (hs : ∀ a : L, algebraMap L M a ∈ W → ∃ c ∈ O,
      W.valuation (algebraMap L M a - algebraMap L M (algebraMap k₁ L c)) < 1)
    (y : M) (hyW : y ∈ W) (hy : IsAlgebraic L y) :
    ∃ c ∈ O, W.valuation (y - algebraMap L M (algebraMap k₁ L c)) < 1 := by
  classical
  obtain ⟨p, hp0, hpy⟩ := hy
  obtain ⟨i0, hi0, hmax⟩ := p.support.exists_max_image
    (fun j => W.valuation (algebraMap L M (p.coeff j))) (Polynomial.support_nonempty.2 hp0)
  have hd : p.coeff i0 ≠ 0 := Polynomial.mem_support_iff.1 hi0
  have hvd : W.valuation (algebraMap L M (p.coeff i0)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]; exact hd
  let a : ℕ → M := fun i => algebraMap L M (p.coeff i / p.coeff i0)
  have haW : ∀ i, a i ∈ W := by
    intro i
    rw [← W.valuation_le_one_iff]
    simp only [a, map_div₀]
    by_cases hi : i ∈ p.support
    · exact (div_le_one₀ (zero_lt_iff.2 hvd)).2 (hmax i hi)
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, map_zero, zero_div]; exact zero_le'
  have hai0 : a i0 = 1 := by simp only [a, div_self hd, map_one]
  have hrel : ∑ i ∈ Finset.range (p.natDegree + 1), a i * y ^ i = 0 := by
    have h := hpy
    rw [aeval_eq_sum_range] at h
    have e : ∑ i ∈ Finset.range (p.natDegree + 1), a i * y ^ i =
        (algebraMap L M (p.coeff i0))⁻¹ * ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • y ^ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [a, map_div₀, Algebra.smul_def]; ring
    rw [e, h, mul_zero]
  choose o ho hlt using fun i => hs _ (haW i)
  let ι := (algebraMap L M).comp (algebraMap k₁ L)
  let π := IsLocalRing.residue W
  let φ := grdOneResHom ι O W hov
  have hφ : ∀ c : O, φ (IsLocalRing.residue O c) = π (grdOneLoc ι O W hov c) := fun c => by
    haveI := grdOneLoc_isLocalHom ι O W hov
    exact IsLocalRing.ResidueField.map_residue _ c
  have hπeq : ∀ u v : W, W.valuation ((u : M) - v) < 1 → π u = π v := fun u v h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).2 ((ValuationSubring.valuation_lt_one_iff W _).2 h)
  let A : ℕ → W := fun i => ⟨a i, haW i⟩
  let Y : W := ⟨y, hyW⟩
  have hAo : ∀ i, π (A i) = π (grdOneLoc ι O W hov ⟨o i, ho i⟩) := fun i => hπeq _ _ (hlt i)
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), A i * Y ^ i = 0 := by
    apply Subtype.ext
    show W.subtype (∑ i ∈ Finset.range (p.natDegree + 1), A i * Y ^ i) = 0
    rw [map_sum]; simp only [map_mul, map_pow]; exact hrel
  let R : (IsLocalRing.ResidueField O)[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
    C (IsLocalRing.residue O ⟨o i, ho i⟩) * X ^ i
  have heval : R.eval₂ φ (π Y) = 0 := by
    simp only [R, eval₂_finset_sum, eval₂_mul, eval₂_C, eval₂_X_pow, hφ]
    have hz : π (∑ i ∈ Finset.range (p.natDegree + 1), A i * Y ^ i) = 0 := by rw [hsum, map_zero]
    rw [← hz, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hAo i]
  have hR0 : R ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff i0) h0
    simp only [R, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Polynomial.le_natDegree_of_mem_supp _ hi0)))] at hc
    have h1 := hφ ⟨o i0, ho i0⟩
    rw [hc, map_zero, ← hAo i0, show A i0 = 1 from Subtype.ext hai0, map_one] at h1
    exact zero_ne_one h1
  obtain ⟨ab, hab⟩ := mem_range_of_eval2_eq_zero_of_isAlgClosed φ R hR0 (π Y) heval
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective ab
  refine ⟨c, c.2, ?_⟩
  rw [hφ c] at hab
  have h2 : π (Y - grdOneLoc ι O W hov c) = 0 := by rw [map_sub, hab, sub_self]
  exact (ValuationSubring.valuation_lt_one_iff W _).1 ((IsLocalRing.residue_eq_zero_iff _).1 h2)
