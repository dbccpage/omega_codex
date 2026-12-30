import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialIdealHeight

open MvPolynomial

theorem height_max (k : Type) [Field k] :
    ∀ (n : ℕ) (M : Ideal (MvPolynomial (Fin n) k)), M.IsMaximal → M.height = n := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have h1 : (M.height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin 0) k) :=
      Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field] at h1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_zero, add_zero] at h1
    have h3 : M.height ≤ 0 := by exact_mod_cast h1
    simpa using h3
  | succ n ih =>
    intro M hM
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P : Ideal (Polynomial (MvPolynomial (Fin n) k)) := M.map e
    have hP : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hp : (P.comap (Polynomial.C)).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have : P.LiesOver (P.comap Polynomial.C) := ⟨rfl⟩
    have h2 := Polynomial.height_eq_height_add_one (P.comap Polynomial.C) P
    rw [ih _ hp] at h2
    rw [← RingEquiv.height_map e M]
    change P.height = _
    rw [h2]; push_cast; rfl


theorem exists_ne_zero_common_zero_of_lt (k : Type) [Field k] [IsAlgClosed k] (n r : ℕ)
    (f : Fin r → MvPolynomial (Fin n) k) (hr : r < n)
    (h0 : ∀ i, MvPolynomial.constantCoeff (f i) = 0) :
    ∃ x : Fin n → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  by_contra H
  push Not at H
  classical
  let s : Finset (MvPolynomial (Fin n) k) := Finset.univ.image f
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (s : Set _)
  let m : Ideal (MvPolynomial (Fin n) k) := vanishingIdeal k ({0} : Set (Fin n → k))
  have hm : m.IsMaximal := inferInstance
  have hIm : I ≤ m := by
    rw [Ideal.span_le]
    intro p hp
    simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp
    obtain ⟨i, rfl⟩ := hp
    rw [SetLike.mem_coe, mem_vanishingIdeal_singleton_iff]
    simpa [MvPolynomial.aeval_zero'] using h0 i
  have hZ : zeroLocus k I ⊆ ({0} : Set (Fin n → k)) := by
    intro x hx
    by_contra hx0
    obtain ⟨i, hi⟩ := H x hx0
    apply hi
    have := (mem_zeroLocus_iff.mp hx) (f i) (Ideal.subset_span (by simp [s]))
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  have hmr : m ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact vanishingIdeal_anti_mono hZ
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (ne_top_of_le_ne_top hm.ne_top hIm)
  have hpp : p.IsPrime := hp.1.1
  have hpm : p = m := by
    have : m ≤ p := hmr.trans ((Ideal.radical_mono hp.1.2).trans_eq hpp.radical)
    exact (hm.eq_of_le hpp.ne_top this).symm
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  rw [hpm, height_max k n m hm] at h1
  have h2 : s.card ≤ r := by
    calc s.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  have : (n : ℕ∞) ≤ r := h1.trans (by exact_mod_cast h2)
  have : n ≤ r := by exact_mod_cast this
  omega

end PolynomialIdealHeight
end G
end PadicSections
