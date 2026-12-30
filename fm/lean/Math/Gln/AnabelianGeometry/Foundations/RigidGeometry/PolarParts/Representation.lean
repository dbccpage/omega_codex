import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O}

theorem cover_ext_coeff (C : PolarGapLaurentChart D S K) {x y : K} (h : ∀ j i, C.co x j i = C.co y j i) : x = y := by
  have e : C.co (x - y) = 0 := by funext j i; rw [map_sub]; simp [h]
  have hn := (C.nr (x - y) 0 le_rfl).2 (fun j i => by rw [e]; simp)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hn)

theorem coeff_of_eq_of_bounded_of_finite_pole (C : PolarGapLaurentChart D S K) (f : LaurentCoefficientFamily r S) (B : ℤ) (M : ℝ) (hb : ∀ j i, ‖f j i‖ ≤ M)
    (ht : ∀ j i, i < B → f j i = 0) : C.co (C.of f) = f := by
  have : (∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) ∧ ∀ j, Tendsto (f j) atBot (nhds 0) := by
    refine ⟨⟨M, hb⟩, fun j => tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_lt_atBot B] with i hi
    exact (ht j i hi).symm
  exact epsilon_spec ((C.rg f).2 this)

theorem coeff_mul_of_single_coeff (C : PolarGapLaurentChart D S K) (x y : K) (j : Fin (r + 1)) (i0 : ℤ) (hx : ∀ i ≠ i0, C.co x j i = 0)
    (n : ℤ) : C.co (x * y) j n = C.co x j i0 * C.co y j (n - i0) :=
  (C.mu x y j n).unique (hasSum_single i0 fun i hi => by rw [hx i hi, zero_mul])

theorem cover_coeff_one (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (i : ℤ) : C.co 1 j i = if i = 0 then 1 else 0 := by
  have := C.cs 1 j i; rwa [map_one] at this

theorem coeff_const_mul_polarPart (C : PolarGapLaurentChart D S K) (s : S) (x : K) (j : Fin (r + 1)) (n : ℤ) :
    C.co (C.c s * x) j n = s * C.co x j n := by
  rw [coeff_mul_of_single_coeff C _ _ j 0 (fun i hi => by rw [C.cs]; exact if_neg hi), C.cs, if_pos rfl, sub_zero]

def InvDiscCoordinate (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) : K := C.of (Pi.single j (Pi.single (-1) 1))

theorem coeff_invDiscCoordinate (C : PolarGapLaurentChart D S K) (j j' : Fin (r + 1)) (i : ℤ) :
    C.co (InvDiscCoordinate C j) j' i = if j' = j ∧ i = -1 then 1 else 0 := by
  unfold InvDiscCoordinate
  rw [coeff_of_eq_of_bounded_of_finite_pole C _ (-1) 1]
  · by_cases h : j' = j
    · subst h; by_cases hi : i = -1
      · subst hi; simp
      · simp [hi]
    · simp [h]
  · intro a b
    by_cases h : a = j <;> by_cases hb : b = -1 <;> simp [h, hb]
  · intro a b hb
    have : b ≠ -1 := by omega
    by_cases h : a = j <;> simp [h, this]

theorem coeff_invDiscCoordinate_pow (C : PolarGapLaurentChart D S K) (j j' : Fin (r + 1)) (k : ℕ) (i : ℤ) :
    C.co (InvDiscCoordinate C j ^ k) j' i = if (j' = j ∨ k = 0) ∧ i = -(k : ℤ) then 1 else 0 := by
  induction k generalizing i with
  | zero => rw [pow_zero, cover_coeff_one]; simp
  | succ k ih =>
    rw [pow_succ', coeff_mul_of_single_coeff C _ _ j' (-1) (fun i hi => by rw [coeff_invDiscCoordinate]; simp [hi]), ih,
      coeff_invDiscCoordinate]
    by_cases h : j' = j
    · simp only [h, true_and, true_or, if_true, one_mul]
      by_cases hi : i = -((k + 1 : ℕ) : ℤ)
      · rw [if_pos (by push_cast at hi ⊢; omega), if_pos hi]
      · rw [if_neg (by push_cast at hi ⊢; omega), if_neg hi]
    · simp [h]

theorem invDiscCoordinate_mul_of_ne (C : PolarGapLaurentChart D S K) {j j' : Fin (r + 1)} (h : j ≠ j') :
    InvDiscCoordinate C j * InvDiscCoordinate C j' = 0 := by
  refine cover_ext_coeff C fun a n => ?_
  rw [coeff_mul_of_single_coeff C _ _ a (-1) (fun i hi => by rw [coeff_invDiscCoordinate]; simp [hi]), coeff_invDiscCoordinate,
    coeff_invDiscCoordinate, map_zero]
  by_cases ha : a = j
  · subst ha; simp [h]
  · simp [ha]

theorem pt_eq_one_sub_mul_invDiscCoordinate (C : PolarGapLaurentChart D S K) (j : Fin (r + 1)) (y : S) : C.pt j y = 1 - C.c y * InvDiscCoordinate C j := by
  unfold Lr.pt
  congr 1
  refine cover_ext_coeff C fun a n => ?_
  rw [coeff_const_mul_polarPart, coeff_invDiscCoordinate, coeff_of_eq_of_bounded_of_finite_pole C _ (-1) ‖y‖]
  · by_cases ha : a = j
    · subst ha; by_cases hn : n = -1
      · subst hn; simp
      · simp [hn]
    · simp [ha]
  · intro a b
    by_cases h : a = j <;> by_cases hb : b = -1 <;> simp [h, hb]
  · intro a b hb
    have : b ≠ -1 := by omega
    by_cases h : a = j <;> simp [h, this]

theorem prod_one_add_invDiscCoordinate_mul (C : PolarGapLaurentChart D S K) (A : Fin (r + 1) → K) (s : Finset (Fin (r + 1))) :
    ∏ j ∈ s, (1 + InvDiscCoordinate C j * A j) = 1 + ∑ j ∈ s, InvDiscCoordinate C j * A j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
    have : InvDiscCoordinate C a * A a * ∑ j ∈ s, InvDiscCoordinate C j * A j = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : a ≠ j := fun e => ha (e ▸ hj)
      calc InvDiscCoordinate C a * A a * (InvDiscCoordinate C j * A j)
          = (InvDiscCoordinate C a * InvDiscCoordinate C j) * (A a * A j) := by ring
        _ = 0 := by rw [invDiscCoordinate_mul_of_ne C hne, zero_mul]
    linear_combination this

def MaxGapSucc (D : PolarGapData r O) : ℕ := D.Γ.sup (fun p => p.2) + 1

theorem eq_sum_coeff_mul_invDiscCoordinate_pow (C : PolarGapLaurentChart D S K) (z : K) (hz : C.h z = z) :
    z = ∑ j, ∑ k ∈ Finset.range (MaxGapSucc D), C.c (C.co z j (-((k : ℤ) + 1))) * InvDiscCoordinate C j ^ (k + 1) := by
  obtain ⟨hz0, hzg⟩ := (C.ft z).2.2.2.1 hz
  refine cover_ext_coeff C fun a n => ?_
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  simp_rw [map_sum, Finset.sum_apply, coeff_const_mul_polarPart, coeff_invDiscCoordinate_pow]
  rw [Finset.sum_eq_single a]
  · rcases lt_or_ge n 0 with hn | hn
    · have hm : n = -(((n.natAbs - 1 : ℕ) : ℤ) + 1) := by omega
      by_cases hM : n.natAbs - 1 < MaxGapSucc D
      · rw [Finset.sum_eq_single (n.natAbs - 1)]
        · rw [if_pos ⟨Or.inl rfl, by push_cast at hm ⊢; omega⟩, mul_one, ← hm]
        · intro k _ hk
          rw [if_neg (by push_cast; omega), mul_zero]
        · intro h; exact absurd (Finset.mem_range.2 hM) h
      · rw [Finset.sum_eq_zero fun k hk => by
          rw [if_neg (by have := Finset.mem_range.1 hk; push_cast; omega), mul_zero]]
        have hp : ((a, n.natAbs - 1) : PolarIndex r) ∉ D.Γ := by
          intro hp
          have := Finset.le_sup (f := fun p : PolarIndex r => p.2) hp
          simp only at this
          exact hM (by unfold MaxGapSucc; omega)
        have := hzg _ hp
        simp only [po] at this
        rw [hm]; push_cast at this ⊢; exact this
    · rw [hz0 a n hn, Finset.sum_eq_zero fun k _ => by rw [if_neg (by push_cast; omega), mul_zero]]
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg (by push_cast; intro h; rcases h.1 with h | h; exact hb h.symm; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h
