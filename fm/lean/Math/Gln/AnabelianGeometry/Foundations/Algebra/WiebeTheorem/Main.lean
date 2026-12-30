import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.KoszulSyzygies
import Gln.AnabelianGeometry.Foundations.Algebra.WiebeTheorem.Determinant

noncomputable section

namespace PadicSections
namespace G

open MvPowerSeries Matrix

theorem prod_X_pow_eq_monomial₃ {k : Type} [Field k] {n : ℕ} (m : ℕ) (s : Finset (Fin n)) :
    (∏ i ∈ s, (X i : MvPowerSeries (Fin n) k) ^ m) =
      monomial (∑ i ∈ s, Finsupp.single i m) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, X_pow_eq, monomial_mul_monomial, one_mul]

theorem prod_X_pow_pred_notMem_span_X_pow {k : Type} [Field k] {n N : ℕ} (hN : 1 ≤ N) :
    (∏ i, (X i : MvPowerSeries (Fin n) k) ^ (N - 1)) ∉
      Ideal.span (Set.range fun i : Fin n => (X i : MvPowerSeries (Fin n) k) ^ N) := by
  classical
  intro hmem
  set e : Fin n →₀ ℕ := ∑ i, Finsupp.single i (N - 1) with he
  have hei : ∀ i, e i = N - 1 := by
    intro i
    rw [he, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq' Finset.univ i (fun _ => N - 1), if_pos (Finset.mem_univ _)]
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  have h1 : coeff e (∏ i, (X i : MvPowerSeries (Fin n) k) ^ (N - 1)) = 1 := by
    rw [prod_X_pow_eq_monomial₃, ← he, coeff_monomial_same]
  have h0 : coeff e (∑ i, c i * (X i : MvPowerSeries (Fin n) k) ^ N) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [X_pow_eq, coeff_mul_monomial, if_neg]
    rw [Finsupp.single_le_iff, hei]
    omega
  rw [hc, h1] at h0
  exact one_ne_zero h0

theorem wiebeDetNeZero_holds : WiebeDetNeZero := by
  classical
  intro k _ n N Φ h
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exfalso
    subst hN
    have h1 := h ⟨0, hn⟩
    rw [pow_zero] at h1
    have hle : Ideal.span (Set.range (Φ *ᵥ fun j => (X j : MvPowerSeries (Fin n) k))) ≤
        RingHom.ker (constantCoeff (σ := Fin n) (R := k)) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp [Matrix.mulVec, dotProduct, constantCoeff_X]
    have := hle h1
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  set x : Fin n → MvPowerSeries (Fin n) k := fun j => X j with hx
  set J := Ideal.span (Set.range fun i : Fin n => (X i : MvPowerSeries (Fin n) k) ^ N) with hJ
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (h i)
  set T := Matrix.of c * Φ with hT
  set T0 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) k) :=
    diagonal fun i => X i ^ (N - 1) with hT0
  have hTx : ∀ i, (T *ᵥ x) i = X i ^ N := by
    intro i
    rw [hT, ← Matrix.mulVec_mulVec, ← hc i]
    simp [Matrix.mulVec, dotProduct, x]
  have hT0x : ∀ i, (T0 *ᵥ x) i = X i ^ N := by
    intro i
    rw [hT0, mulVec_diagonal, hx, ← pow_succ, Nat.sub_add_cancel hN]
  set π := Ideal.Quotient.mk J with hπ
  have hw : ∀ i, π (X i ^ N) = 0 := fun i =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hQT : T.map π *ᵥ (π ∘ x) = 0 := by
    ext i
    rw [← RingHom.map_mulVec, hTx, hw, Pi.zero_apply]
  have hQT0 : T0.map π *ᵥ (π ∘ x) = 0 := by
    ext i
    rw [← RingHom.map_mulVec, hT0x, hw, Pi.zero_apply]
  have hsyz : ∀ i, ∃ a : Fin n → Fin n → (MvPowerSeries (Fin n) k ⧸ J),
      T0.map π i - T.map π i = fun l => ∑ j, (a j l - a l j) * (π ∘ x) j := by
    intro i
    have hr : ∑ l, (fun l => T0 i l - T i l) l * X l = 0 := by
      have e1 := hT0x i
      have e2 := hTx i
      simp only [Matrix.mulVec, dotProduct, x] at e1 e2
      simp only [sub_mul, Finset.sum_sub_distrib, e1, e2, sub_self]
    refine ⟨fun j l => π (koszulSyzygyCoeff (fun l => T0 i l - T i l) j l), ?_⟩
    ext l
    have := syzygy_eq_koszul_sum (fun l => T0 i l - T i l) hr l
    simp only [Pi.sub_apply, Matrix.map_apply, Function.comp_apply]
    rw [← map_sub, this, map_sum]
    simp only [map_mul, map_sub, hx]
  have hdet := det_eq_of_sub_koszul (T.map π) (T0.map π) (π ∘ x) hQT hQT0 hsyz
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.map_det] at hdet
  intro hΦ
  have hT0d : T0.det = ∏ i, (X i : MvPowerSeries (Fin n) k) ^ (N - 1) := by
    rw [hT0, det_diagonal]
  have hTd : T.det = 0 := by rw [hT, det_mul, hΦ, mul_zero]
  rw [hTd, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, hT0d] at hdet
  exact prod_X_pow_pred_notMem_span_X_pow (k := k) hN hdet

end G
end PadicSections
