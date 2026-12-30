import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.TangentVectors
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinSoluble ArtinSoluble.CA Module ArtinAllFields ArtinAllFields.Gal Finset

variable {R k : Type} [CommRing R] [Field k] {f : R →+* k} {s : Set R} {d : R → k} {n : ℕ} {t : Fin n → R}

def ht (a c : Fin (n + 1)) : ℕ := (a.1 - c.1) + (c.1 - a.1)

theorem ht_le (a c : Fin (n + 1)) : ht a c ≤ n := by unfold ht; omega
theorem ht_self (a : Fin (n + 1)) : ht a a = 0 := by simp [ht]

variable (d) in
def Below (h : ℕ) (y : Mat n R) : Prop := ∀ a c, ht a c < h → d (y a c) = 0

omit [CommRing R] in
theorem Below.mono {h h' : ℕ} {y : Mat n R} (b : Below d h y) (le : h' ≤ h) : Below d h' y := fun a c l => b a c (l.trans_le le)

theorem map_omul_diag (ht0 : f ∘ t = 0) (x y : Mat n R) (i) : f (triangularAlgebraMul t x y i i) = f (x i i) * f (y i i) := by
  have := congrFun₂ (map_orderMul (f := f) t (x := x) (y := y)) i i
  rw [Matrix.map_apply, ht0] at this
  conv_rhs at this => rw [orderMul_apply, sum_eq_single i (fun m _ ne => by rw [cst_zero, if_neg (by omega)]; simp) (by simp)]
  simpa using this

variable (hd : d ∈ Der f s) (ht0 : f ∘ t = 0) (dt : ∀ j, d (t j) = 0)
include hd

theorem d_zero' : d 0 = 0 := (AddMonoidHom.mk' d hd.1).map_zero
theorem d_one' : d 1 = 0 := by simpa using hd.2.1 1 1
theorem d_sum' {I : Type} (J : Finset I) (a : I → R) : d (∑ i ∈ J, a i) = ∑ i ∈ J, d (a i) := map_sum (AddMonoidHom.mk' d hd.1) a J
theorem d_sub' (a c) : d (a - c) = d a - d c := (AddMonoidHom.mk' d hd.1).map_sub a c

theorem Below.one (h : ℕ) : Below d h (1 : Mat n R) := fun a c _ => by
  rw [Matrix.one_apply]; split_ifs; exacts [d_one' hd, d_zero' hd]

include ht0 dt

theorem derivation_omul_least_height {h : ℕ} {x y : Mat n R} (hx : Below d h x) (hy : Below d h y) {i l} (hil : ht i l ≤ h) :
    d (triangularAlgebraMul t x y i l) = d (x i l) * f (y l l) + f (x i i) * d (y i l) := by
  have dc (i m l : Fin (n + 1)) : d (cst t i m l) = 0 := prod_induction _ (d · = 0) (fun a c x y => by simp [hd.2.1, x, y]) (d_one' hd)
    fun a _ => by split_ifs; exacts [dt a, d_one' hd]
  simp only [orderMul_apply, d_sum' hd, hd.2.1, dc, map_mul, map_cst, ht0, cst_zero, mul_zero, add_zero, mul_add, sum_add_distrib]
  rw [sum_eq_single i, sum_eq_single l, add_comm]
  · rw [if_pos (by omega), if_pos (by omega)]; ring
  all_goals first
    | exact fun a => absurd (mem_univ _) a
    | intro m _ ne
      split_ifs with c
      · first
          | rw [hx i m (by unfold ht at hil ⊢; omega)]; simp
          | rw [hy m l (by unfold ht at hil ⊢; omega)]; simp
      · simp

theorem Below.below_twistedMul {h : ℕ} {x y : Mat n R} (hx : Below d h x) (hy : Below d h y) : Below d h (ArtinAllFields.Gal.triangularAlgebraMul t x y) := fun a c l => by
  rw [derivation_omul_least_height hd ht0 dt hx hy l.le, hx a c l, hy a c l]; simp

omit ht0 dt in
theorem Below.sub_one {h : ℕ} {y : Mat n R} (hy : Below d h y) : Below d h (y - 1) := fun a c l => by
  rw [Matrix.sub_apply, d_sub' hd, hy a c l, Below.one hd h a c l, sub_zero]

theorem Below.opow {h : ℕ} {y : Mat n R} (hy : Below d h y) : ∀ m, Below d h (ArtinAllFields.Gal.opow t y m)
  | 0 => by rw [opow_zero]; exact Below.one hd h
  | m + 1 => by rw [opow_succ]; exact (Below.opow hy m).below_twistedMul hd ht0 dt hy

omit hd dt in
theorem opow_diag (y : Mat n R) (i) : ∀ m, f (ArtinAllFields.Gal.opow t y m i i) = f (y i i) ^ m
  | 0 => by simp
  | m + 1 => by rw [opow_succ, map_omul_diag ht0, opow_diag y i m, pow_succ]

theorem opow_next {h : ℕ} {y : Mat n R} (hy : Below d h y) {i l} (hil : ht i l ≤ h) : ∀ m : ℕ,
    d (ArtinAllFields.Gal.opow t y m i l) = d (y i l) * ∑ c ∈ range m, f (y i i) ^ c * f (y l l) ^ (m - 1 - c)
  | 0 => by simpa using Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l))
  | m + 1 => by
    rw [opow_succ, derivation_omul_least_height hd ht0 dt (hy.opow hd ht0 dt m) hy hil, opow_next hy hil m, opow_diag ht0, sum_range_succ,
      mul_add, mul_assoc, sum_mul]
    simp only [add_tsub_cancel_right, Nat.sub_self, pow_zero, mul_one]
    congr 1
    · congr 1
      refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [mul_assoc, ← pow_succ, show m - 1 - c + 1 = m - c by omega]
    · ring

theorem orderPolyShift_next {h : ℕ} {η : Fin (n + 1) → R} {y : Mat n R} (hy : Below d h y) {i l} (hil : ht i l ≤ h) :
    d (ArtinAllFields.Gal.orderPolyShift t η y i l) = ∑ a, (d (η a) * f (ArtinAllFields.Gal.opow t (y - 1) a i l) +
      f (η a) * (d (y i l) * ∑ c ∈ range a.1, (f (y i i) - 1) ^ c * (f (y l l) - 1) ^ (a.1 - 1 - c))) := by
  simp only [ArtinAllFields.Gal.orderPolyShift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, d_sum' hd, hd.2.1]
  refine sum_congr rfl fun a _ => ?_
  rw [opow_next hd ht0 dt (hy.sub_one hd) hil, Matrix.sub_apply, d_sub' hd, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l))]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_zero]
  ring

theorem below_unipotentInv_and_deriv {up : Bool} {K : Mat n R} (hK : IsUni up K) : ∀ (h : ℕ), Below d h K →
    Below d h (uinv t K) ∧ ∀ i l, ht i l ≤ h → d (uinv t K i l) = - d (K i l) := by
  suffices A : ∀ h, Below d h K → Below d h (uinv t K) → ∀ i l, ht i l ≤ h → d (uinv t K i l) = - d (K i l) by
    intro h hb
    have B : Below d h (uinv t K) := by
      induction h with
      | zero => exact fun a c l => absurd l (Nat.not_lt_zero _)
      | succ h ih => exact fun a c l => by rw [A h (hb.mono h.le_succ) (ih (hb.mono h.le_succ)) a c (Nat.le_of_lt_succ l), hb a c l, neg_zero]
    exact ⟨B, A h hb B⟩
  intro h hb hu i l hil
  have := derivation_omul_least_height hd ht0 dt hu hb hil
  rw [show triangularAlgebraMul t (uinv t K) K = 1 from congrArg El.y (hK.uinv t).2.1, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l)), (hK.uinv t).1.2 i, hK.2 l, map_one] at this
  linear_combination -this

theorem conj_next {up : Bool} {K x : Mat n R} (hK : IsUni up K) {h : ℕ} (hk : Below d h K) (hx : Below d h x) {i l} (hil : ht i l ≤ h) :
    d (triangularAlgebraMul t (triangularAlgebraMul t (uinv t K) x) K i l) = d (x i l) + (f (x i i) - f (x l l)) * d (K i l) := by
  obtain ⟨hu, du⟩ := below_unipotentInv_and_deriv hd ht0 dt hK h hk
  rw [derivation_omul_least_height hd ht0 dt (hu.below_twistedMul hd ht0 dt hx) hk hil, derivation_omul_least_height hd ht0 dt hu hx hil, du i l hil, map_omul_diag ht0,
    (hK.uinv t).1.2 i, hK.2 l]
  simp only [map_one]
  ring

omit hd dt in
theorem minor_mul (j : Fin n) (x y : Mat n R) : f (minor t j (triangularAlgebraMul t x y)) = f (minor t j x) * f (minor t j y) := by
  simp [minor_algebraMul_eq_mul_add_defect, show f (t j) = 0 from congrFun ht0 j]

theorem deriv_gmul_central {g g' : El n R} (hg : ∀ a c, d (g.y a c) = 0) (hg' : ∀ a c, d (g'.y a c) = 0) (j) :
    d ((groupLaw₂ t g g').e j) = f (minor t j g.y) * d (g'.e j) + d (g.e j) * f (minor t j g'.y) := by
  have hd' : d ∈ Der f (Set.range t) := ⟨hd.1, hd.2.1, Set.forall_mem_range.2 dt⟩
  have e {y : Mat n R} (hy : ∀ a c, d (y a c) = 0) : NonSpan.ev d y = 0 :=
    NonSpan.ent.injective (by ext a c; simpa [NonSpan.ent_ev] using hy a c)
  have h1 := NonSpan.d_defect hd' (e hg) (e hg') j
  have h2 := NonSpan.d_defect hd' (e hg') (e hg) j
  simp only [groupLaw₂, d_sub' hd, hd.1, hd.2.1, h1.1, h1.2, h2.2, dt j, map_mul, show f (t j) = 0 from congrFun ht0 j]
  ring

end ArtinAllFieldsProofs.YSeeds
