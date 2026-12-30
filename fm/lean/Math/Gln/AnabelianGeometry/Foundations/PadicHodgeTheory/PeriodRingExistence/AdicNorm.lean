import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRingExistence.AdicExponents

noncomputable section
open Classical

namespace PadicSections.G.FiltrationRingNorm
open PadicSections.G.IdealPowerFiltration

variable {R : Type} [CommRing R] {A : Subring R} {I : Ideal A} {πA : A} (r : ℝ)

def v (A : Subring R) (I : Ideal A) (πA : A) (y : R) : ℤ := sSup (E A I πA y)

def N (A : Subring R) (I : Ideal A) (πA : A) (y : R) : ℝ := if y = 0 then 0 else r ^ v A I πA y

theorem v_mem (h : Hyp A I πA) {y : R} (hy : y ≠ 0) : v A I πA y ∈ E A I πA y :=
  Int.csSup_mem (E_nonempty h y) (E_bdd h hy)

theorem mem_iff (h : Hyp A I πA) {y : R} (hy : y ≠ 0) (z : ℤ) : z ∈ E A I πA y ↔ z ≤ v A I πA y :=
  ⟨fun hz => le_csSup (E_bdd h hy) hz, fun hz => E_down (v_mem h hy) hz⟩

variable {r}

theorem N_le_iff (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (y : R) (z : ℤ) :
    N r A I πA y ≤ r ^ z ↔ z ∈ E A I πA y := by
  by_cases hy : y = 0
  · subst hy; simp only [N, if_true]; exact ⟨fun _ => E_zero z, fun _ => (zpow_pos hr0 z).le⟩
  · simp only [N, hy, if_false]
    rw [zpow_le_zpow_iff_right_of_lt_one₀ hr0 hr1, mem_iff h hy]

theorem N_nonneg (hr0 : 0 < r) (y : R) : 0 ≤ N r A I πA y := by
  unfold N; split_ifs
  · exact le_rfl
  · exact (zpow_pos hr0 _).le

theorem N_zero : N r A I πA 0 = 0 := by simp [N]

theorem N_ne (h : Hyp A I πA) {y : R} (hy : y ≠ 0) : N r A I πA y = r ^ v A I πA y := by simp [N, hy]

theorem N_eq_zero (hr0 : 0 < r) {y : R} (hy : N r A I πA y = 0) : y = 0 := by
  by_contra h'
  simp only [N, h', if_false] at hy
  exact (zpow_pos hr0 _).ne' hy

theorem N_add (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (x y : R) :
    N r A I πA (x + y) ≤ max (N r A I πA x) (N r A I πA y) := by
  by_cases hx : x = 0
  · subst hx; simp [N_zero, N_nonneg hr0]
  by_cases hy : y = 0
  · subst hy; simp [N_zero, N_nonneg hr0]
  set z := min (v A I πA x) (v A I πA y)
  have h1 : z ∈ E A I πA (x + y) :=
    E_add h (E_down (v_mem h hx) (min_le_left _ _)) (E_down (v_mem h hy) (min_le_right _ _))
  refine ((N_le_iff h hr0 hr1 _ z).mpr h1).trans ?_
  rw [N_ne h hx, N_ne h hy]
  rcases min_choice (v A I πA x) (v A I πA y) with hz | hz
  · rw [show z = v A I πA x from hz]; exact le_max_left _ _
  · rw [show z = v A I πA y from hz]; exact le_max_right _ _

theorem N_mul (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (x y : R) :
    N r A I πA (x * y) ≤ N r A I πA x * N r A I πA y := by
  by_cases hx : x = 0
  · subst hx; simp [N_zero]
  by_cases hy : y = 0
  · subst hy; simp [N_zero]
  have h1 := E_mul (v_mem h hx) (v_mem h hy)
  refine ((N_le_iff h hr0 hr1 _ _).mpr h1).trans ?_
  rw [N_ne h hx, N_ne h hy, zpow_add₀ hr0.ne']

theorem N_neg (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (y : R) : N r A I πA (-y) = N r A I πA y := by
  by_cases hy : y = 0
  · subst hy; simp
  have hy' : -y ≠ 0 := neg_ne_zero.mpr hy
  rw [N_ne h hy, N_ne h hy']
  congr 1
  unfold v; congr 1; ext z; exact E_neg_iff

theorem N_pi (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (y : R) :
    N r A I πA ((πA : R) * y) = r * N r A I πA y := by
  by_cases hy : y = 0
  · subst hy; simp [N_zero]
  have hy' : (πA : R) * y ≠ 0 := fun h0 => hy (h.nzd y h0)
  rw [N_ne h hy, N_ne h hy']
  have : v A I πA ((πA : R) * y) = v A I πA y + 1 := by
    apply le_antisymm
    · have := (mem_iff h hy _).mp (E_pi_down (v_mem h hy'))
      omega
    · exact (mem_iff h hy' _).mp (E_pi_up h (v_mem h hy))
  rw [this, zpow_add_one₀ hr0.ne', mul_comm]

theorem N_A (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) {a : R} (ha : a ∈ A) : N r A I πA a ≤ 1 := by
  have := (N_le_iff h hr0 hr1 a 0).mpr (E_A ha)
  simpa using this

theorem adicNorm_le_pow_iff_mem_pow (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (a : A) (n : ℕ) :
    N r A I πA (a : R) ≤ r ^ n ↔ a ∈ I ^ n := by
  rw [← zpow_natCast, N_le_iff h hr0 hr1, natCast_mem_adicExponents_iff_mem_pow h]

theorem N_map (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) (G : R →+* R)
    (hG : ∀ y z, z ∈ E A I πA y → z ∈ E A I πA (G y)) (y : R) : N r A I πA (G y) ≤ N r A I πA y := by
  by_cases hy : y = 0
  · subst hy; simp [N_zero]
  rw [N_ne h hy, N_le_iff h hr0 hr1]
  exact hG _ _ (v_mem h hy)

theorem N_sup (h : Hyp A I πA) {y : R} (hy : y ≠ 0) (x : ℝ) (hx : ∀ z ∈ E A I πA y, x ≤ r ^ z) :
    x ≤ N r A I πA y := by
  rw [N_ne h hy]; exact hx _ (v_mem h hy)

def rn (h : Hyp A I πA) (hr0 : 0 < r) (hr1 : r < 1) : RingNorm R where
  toFun := N r A I πA
  map_zero' := N_zero
  add_le' x y := (N_add h hr0 hr1 x y).trans (max_le_add_of_nonneg (N_nonneg hr0 _) (N_nonneg hr0 _))
  neg' := N_neg h hr0 hr1
  mul_le' := N_mul h hr0 hr1
  eq_zero_of_map_eq_zero' _ := N_eq_zero hr0

end PadicSections.G.FiltrationRingNorm
