import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem eq_zero_of_sum_smul_dlog_eq_zero {q : ℕ} {k F : Type u} [Field k] [Field F] [Algebra k F] (hq : q.Prime)
    (hDExact : QthPowerOfDEqZeroOn q k F) (hDivPow : DivisorOfQthRootOn q k F) (hDlogProd : DlogProdZPowOn k F)
    (hDivProd : DivisorProdZPowOn k F) (V : HPlace k F) (t : F) (ht : IsUnif V t)
    {s : ℕ} (f : Fin s → F) (D : Fin s → HDiv k F) (hfD : ∀ i, f i ≠ 0 ∧ IsDivOf k F (f i) (q • D i))
    (hprin : ∀ n : Fin s → ℤ, ∑ i, n i • D i ∈ Prin k F → ∀ i, (q : ℤ) ∣ n i)
    (n : Fin s → ℕ) (hn : ∀ i, n i < q) (hrel : ∑ i, (n i : k) • dlog (k := k) (f i) = 0) :
    ∀ i, n i = 0 := by
  have h1 : ∑ i, ((n i : ℤ)) • dlog (k := k) (f i) = 0 := by
    rw [← hrel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_smul_eq_nsmul]
    first
    | exact natCast_zsmul (dlog (k := k) (f i)) (n i)
    | simp
    | norm_cast
  rw [← hDlogProd s f (fun i => (n i : ℤ)) (fun i => (hfD i).1)] at h1
  set g := ∏ i, f i ^ ((n i : ℤ)) with hg
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hfD i).1
  have hdg : dd (k := k) g = 0 := by
    unfold dlog at h1
    rwa [smul_eq_zero, or_iff_right (inv_ne_zero hg0)] at h1
  obtain ⟨w, hw⟩ := hDExact V t ht g hdg
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne_zero] at hw
    exact hg0 hw
  have hdiv := hDivProd s f (fun i => q • D i) (fun i => (n i : ℤ)) hfD
  have hsum : ∑ i, ((n i : ℤ)) • (q • D i) = q • ∑ i, ((n i : ℤ)) • D i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [hsum, ← hg, hw] at hdiv
  have hwD := hDivPow w _ hw0 hdiv
  have hdvd := hprin (fun i => (n i : ℤ)) ⟨w, hw0, hwD⟩
  intro i
  exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 (hdvd i)) (hn i)

theorem eq_of_pow_char_eq_pow_char_for_frobenius {q : ℕ} {k : Type u} [Field k] [CharP k q] (hq : q.Prime) (x y : k)
    (h : x ^ q = y ^ q) : x = y := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (x - y) ^ q = 0 := by rw [sub_pow_char, h, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff hq.ne_zero).1 h0)

theorem dlogIndependentImplication_holds (q : ℕ) : DlogIndependentImplication.{u} q := by
  intro hPl hCD hCDl hFq hDP hDE hDPw hDPr k F _ _ _ _ _ hq hF s f D hfD hprin
  obtain ⟨V, t, ht⟩ := hPl k F hq hF
  obtain ⟨C, hC⟩ := hCD k F hq hF V t ht
  choose r hr using fun a : k => IsAlgClosed.exists_pow_nat_eq a hq.pos
  have hr0 : r 0 = 0 := eq_of_pow_char_eq_pow_char_for_frobenius hq _ _ (by rw [hr, zero_pow hq.ne_zero])
  have hr1 : r 1 = 1 := eq_of_pow_char_eq_pow_char_for_frobenius hq _ _ (by rw [hr, one_pow])
  have hCs : ∀ g : Fin s → k, ∑ i, g i • dlog (k := k) (f i) = 0 →
      ∑ i, r (g i) • dlog (k := k) (f i) = 0 := by
    intro g hg
    have h := congrArg C hg
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hr (g i), ← algebraMap_smul F (r (g i) ^ q), map_pow, hC.semi, algebraMap_smul,
      hCDl k F hq hF C hC (f i) (hfD i).1, hr]
  have key : ∀ S : Finset (Fin s), ∀ g : Fin s → k, (∀ i ∉ S, g i = 0) →
      ∑ i, g i • dlog (k := k) (f i) = 0 → g = 0 := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      intro g hS hrel
      by_contra hg
      obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := by
        by_contra h
        push Not at h
        exact hg (funext h)
      have hi₀S : i₀ ∈ S := by
        by_contra h
        exact hi₀ (hS i₀ h)
      let h : Fin s → k := fun i => (g i₀)⁻¹ * g i
      have hh1 : h i₀ = 1 := inv_mul_cancel₀ hi₀
      have hrelh : ∑ i, h i • dlog (k := k) (f i) = 0 := by
        have := congrArg (fun x => (g i₀)⁻¹ • x) hrel
        simp only [Finset.smul_sum, smul_smul, smul_zero] at this
        exact this
      have hrel' := hCs h hrelh
      let d : Fin s → k := fun i => r (h i) - h i
      have hreld : ∑ i, d i • dlog (k := k) (f i) = 0 := by
        simp only [d, sub_smul, Finset.sum_sub_distrib, hrel', hrelh, sub_zero]
      have hd : ∀ i ∉ S.erase i₀, d i = 0 := by
        intro i hi
        rw [Finset.mem_erase, not_and_or, not_not] at hi
        rcases hi with rfl | hi
        · simp only [d, hh1, hr1, sub_self]
        · have : h i = 0 := by simp only [h, hS i hi, mul_zero]
          simp only [d, this, hr0, sub_self]
      have hd0 := ih _ (Finset.erase_ssubset hi₀S) d hd hreld
      have hfix : ∀ i, h i ^ q = h i := by
        intro i
        have := congrFun hd0 i
        simp only [d, Pi.zero_apply, sub_eq_zero] at this
        rw [← this, hr]
        exact this.symm
      choose n hn hnh using fun i => hFq k hq (h i) (hfix i)
      have hreln : ∑ i, (n i : k) • dlog (k := k) (f i) = 0 := by
        rw [← hrelh]
        exact Finset.sum_congr rfl fun i _ => by rw [hnh i]
      have := eq_zero_of_sum_smul_dlog_eq_zero hq (hDE k F hq hF) (hDPw k F hq hF) (hDP k F hq hF) (hDPr k F hq hF)
        V t ht f D hfD hprin n hn hreln i₀
      rw [hnh i₀, this, Nat.cast_zero] at hh1
      exact zero_ne_one hh1
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  exact congrFun (key Finset.univ g (fun i hi => absurd (Finset.mem_univ i) hi) hg) i

end Z
end PadicSections
