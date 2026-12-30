import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.UltrametricCongruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.TeichmullerPowerSums
import Gln.AnabelianGeometry.Foundations.TraceFormula.PolynomialModel.WordOperator
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusInvariantSum

open Polynomial KummerReductionSourceData PadicNormCongruence TeichmullerPowerSums WordOperatorPolynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem xr_val_eq_xv {K : Type} [Field K] (X : Src K) (u : List (SiV X)) :
    xr (qq X) (fun d w => (d w).val) u = xv X u := by
  induction u with
  | nil => funext w; simp [xr, xv]
  | cons d u ih =>
    funext w
    simp only [xr]
    rw [ih]
    simp only [xv, List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, pow_zero, mul_one, Fin.val_succ, List.getElem_cons_succ, pow_succ,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem xr_add_one_le_pow_length {Sg : Type} (q : ℕ) (ev : Sg → Fin 3 → ℕ) (hev : ∀ d w, ev d w + 1 ≤ q)
    (u : List Sg) (w : Fin 3) : xr q ev u w + 1 ≤ q ^ u.length := by
  induction u with
  | nil => simp [xr]
  | cons d u ih =>
    simp only [xr, List.length_cons, pow_succ]
    have := hev d w
    nlinarith

theorem geo (Q m : ℕ) (hQ : 1 ≤ Q) :
    (Q - 1) * (∑ j ∈ Finset.range m, Q ^ j) + 1 = Q ^ m := by
  obtain ⟨Q0, rfl⟩ : ∃ Q0, Q = Q0 + 1 := ⟨Q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    ring

theorem mul_geom_sum_add_one_le_pow (Q m a : ℕ) (hQ : 1 ≤ Q) (ha : a + 1 ≤ Q) :
    a * (∑ j ∈ Finset.range m, Q ^ j) + 1 ≤ Q ^ m := by
  have h := geo Q m hQ
  have : a * (∑ j ∈ Finset.range m, Q ^ j) ≤ (Q - 1) * (∑ j ∈ Finset.range m, Q ^ j) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem natDegree_Hp_le (c : 𝕂) (P : ℕ) (x : Fin 3 → ℕ) :
    (BranchPolynomialPow c P x).natDegree ≤ P * (x 0 + x 1 + x 2) := by
  unfold BranchPolynomialPow fp
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left P ?_)
  have h1 : ((X - 1 : 𝕂[X]) ^ x 1).natDegree ≤ x 1 := by
    refine natDegree_pow_le.trans ?_
    rw [← C_1, natDegree_X_sub_C, mul_one]
  have h2 : ((X - C c : 𝕂[X]) ^ x 2).natDegree ≤ x 2 := by
    refine natDegree_pow_le.trans ?_
    rw [natDegree_X_sub_C, mul_one]
  refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_X_pow_le _) h1)) h2)

theorem map_Hp {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R) (P : ℕ) (x : Fin 3 → ℕ) :
    (BranchPolynomialPow c P x).map f = BranchPolynomialPow (f c) P x := by
  simp [BranchPolynomialPow, fp, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub]

theorem norm_baseWittRing_le_one {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) (w : W0 X om) :
    ‖(w : 𝕂)‖ ≤ 1 := by
  obtain ⟨w, hw⟩ := w
  refine Subring.closure_induction (p := fun x _ => ‖x‖ ≤ 1) ?_ ?_ ?_ ?_ ?_ ?_ hw
  · rintro x (⟨z, -, rfl⟩ | hx)
    · show ‖algebraMap ℚ_[p] 𝕂 (z : ℚ_[p])‖ ≤ 1
      rw [norm_algebraMap']
      exact PadicInt.norm_le_one z
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]; exact norm_teichmuller_le_one₄ om _
  · simp
  · simp
  · intro x y _ _ hx hy; exact (ultrametric_norm_add_le_max₄ x y).trans (max_le hx hy)
  · intro x _ hx; rwa [norm_neg]
  · intro x y _ _ hx hy; rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem frob_sum {k : Type} [Field k] [CharP k p] (s : ℕ) (Y : Finset (AlgebraicClosure k))
    (hY : ∀ y ∈ Y, y ^ (p ^ s) ∈ Y) (F : AlgebraicClosure k → 𝕂) :
    ∑ y ∈ Y, F (y ^ (p ^ s)) = ∑ y ∈ Y, F y := by
  have hinj : Set.InjOn (fun y : AlgebraicClosure k => y ^ (p ^ s)) Y := by
    intro a _ b _ h
    have : (a - b) ^ (p ^ s) = 0 := by
      simp only at h
      rw [sub_pow_char_pow, h, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp this)
  have himg : Y.image (fun y => y ^ (p ^ s)) = Y := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hY y hy
    · rw [Finset.card_image_of_injOn hinj]
  refine Finset.sum_nbij (fun y => y ^ (p ^ s)) hY hinj ?_ (fun _ _ => rfl)
  intro z hz
  rw [← himg] at hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨y, hy, rfl⟩

end FrobeniusInvariantSum
end Hzk
end G
end PadicSections
