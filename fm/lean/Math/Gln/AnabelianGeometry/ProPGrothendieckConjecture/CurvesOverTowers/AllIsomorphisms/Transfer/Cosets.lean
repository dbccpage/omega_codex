import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
variable {Γ ι : Type} [Group Γ] (J : Subgroup Γ) (q : ι → Γ)
open Classical in
def rcS (s : Γ) (i : ι) : ι := if h : ∃ j, (q j)⁻¹ * (s * q i) ∈ J then h.choose else i
def rcT [Fintype ι] {M : Type} [AddCommGroup M] (e : Γ → M) (s : Γ) : M := ∑ i, e ((q (rcS J q s i))⁻¹ * (s * q i))
variable {J q} {G : Subgroup Γ} (hG : ∀ i, q i ∈ G) (hq : ∀ s ∈ G, ∃! i, (q i)⁻¹ * s ∈ J) {s s' : Γ}
include hG hq
theorem inv_coset_rep_mul_mul_mem (m : s ∈ G) (i : ι) : (q (rcS J q s i))⁻¹ * (s * q i) ∈ J := by
  have h : ∃ j, (q j)⁻¹ * (s * q i) ∈ J := (hq _ (mul_mem m (hG i))).exists
  rw [rcS, dif_pos h]; exact h.choose_spec
theorem coset_index_eq_of_inv_mul_mul_mem (m : s ∈ G) {i j : ι} (h : (q j)⁻¹ * (s * q i) ∈ J) : rcS J q s i = j :=
  (hq _ (mul_mem m (hG i))).unique (inv_coset_rep_mul_mul_mem hG hq m i) h
theorem rc_mul (m : s ∈ G) (m' : s' ∈ G) (i : ι) : rcS J q (s * s') i = rcS J q s (rcS J q s' i) :=
  coset_index_eq_of_inv_mul_mul_mem hG hq (mul_mem m m') (by
    have := mul_mem (inv_coset_rep_mul_mul_mem hG hq m (rcS J q s' i)) (inv_coset_rep_mul_mul_mem hG hq m' i)
    rwa [show (q (rcS J q s (rcS J q s' i)))⁻¹ * (s * q (rcS J q s' i)) * ((q (rcS J q s' i))⁻¹ * (s' * q i)) = (q (rcS J q s (rcS J q s' i)))⁻¹ * (s * s' * q i) by group] at this)
theorem rc_one (i : ι) : rcS J q 1 i = i := coset_index_eq_of_inv_mul_mul_mem hG hq (one_mem _) (by simp)
theorem rc_bij (m : s ∈ G) : Function.Bijective (rcS J q s) :=
  Function.bijective_iff_has_inverse.2 ⟨rcS J q s⁻¹, fun i => by rw [← rc_mul hG hq (inv_mem m) m, inv_mul_cancel, rc_one hG hq], fun i => by rw [← rc_mul hG hq m (inv_mem m), mul_inv_cancel, rc_one hG hq]⟩
variable [Fintype ι]
theorem exists_pow_conj_mem_core (m : s ∈ G) : ∃ n : ℕ, n ≠ 0 ∧ ∀ i, (q i)⁻¹ * (s ^ n * q i) ∈ J := by
  obtain ⟨a, b, ne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => rcS J q (s ^ n)
  wlog l : a < b generalizing a b
  · exact this b a ne.symm h.symm (lt_of_le_of_ne (not_lt.1 l) ne.symm)
  replace h : rcS J q (s ^ a) = rcS J q (s ^ b) := h
  refine ⟨b - a, (Nat.sub_pos_of_lt l).ne', fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (rc_bij hG hq (pow_mem m a)).2 i
  have := inv_coset_rep_mul_mul_mem hG hq (pow_mem m (b - a)) (rcS J q (s ^ a) j)
  rwa [← rc_mul hG hq (pow_mem m _) (pow_mem m _), ← pow_add, Nat.sub_add_cancel l.le, ← congrFun h j] at this
variable {M : Type} [AddCommGroup M] {e : Γ → M}
theorem rc_co (m : s ∈ G) (h : ∀ i, (q i)⁻¹ * (s * q i) ∈ J) : rcT J q e s = ∑ i, e ((q i)⁻¹ * (s * q i)) :=
  Finset.sum_congr rfl fun i _ => by rw [coset_index_eq_of_inv_mul_mul_mem hG hq m (h i)]
variable (ad : ∀ s ∈ J, ∀ s' ∈ J, e (s * s') = e s + e s')
include ad
theorem rc_add (m : s ∈ G) (m' : s' ∈ G) : rcT J q e (s * s') = rcT J q e s + rcT J q e s' := by
  rw [rcT, rcT, rcT, ← (rc_bij hG hq m').sum_comp (fun i => e ((q (rcS J q s i))⁻¹ * (s * q i))), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ad _ (inv_coset_rep_mul_mul_mem hG hq m _) _ (inv_coset_rep_mul_mul_mem hG hq m' i), rc_mul hG hq m m']
  congr 1; group
theorem coset_transfer_pow (m : s ∈ G) (n : ℕ) : rcT J q e (s ^ n) = n • rcT J q e s := by
  induction n with
  | zero =>
    have := rc_add hG hq ad (one_mem G) (one_mem G)
    rw [mul_one] at this
    simpa using this
  | succ n ih => rw [pow_succ, rc_add hG hq ad (pow_mem m n) m, ih, succ_nsmul]
end ProPGrothendieck.CurvesOverTowers
