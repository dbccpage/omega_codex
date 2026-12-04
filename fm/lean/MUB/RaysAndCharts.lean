import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-quaternionic representatives and the equal-sign phase atlas

The task is to parameterize the phase of the equal-sign circle pairs. The comparison
class consists of all complex numbers of norm one, with one real parameter in
the closed interval `[-1,1]` for each chart. The cover costs two charts.
-/

namespace MUBFullBridge.QuaternionicBridge

noncomputable section

abbrev RayVector := Fin 6 → Quaternion ℝ

def rightScale (v : RayVector) (q : Quaternion ℝ) : RayVector := fun k => v k * q

def innerH (b v : RayVector) : Quaternion ℝ := ∑ k, star (b k) * v k

def rayNormSq (v : RayVector) : ℝ := ∑ k, Quaternion.normSq (v k)

def Normalized (v : RayVector) : Prop := rayNormSq v = 1

/-- Homogeneous unbiasedness of two representatives. A ray representative is nonzero. -/
def Unbiased (b v : RayVector) : Prop :=
  Quaternion.normSq (innerH b v) = (1 / 6 : ℝ) * rayNormSq b * rayNormSq v

theorem innerH_add_right (b u v : RayVector) :
    innerH b (u + v) = innerH b u + innerH b v := by
  simp only [innerH, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem innerH_rightScale_right (b v : RayVector) (q : Quaternion ℝ) :
    innerH b (rightScale v q) = innerH b v * q := by
  simp only [innerH, rightScale, Finset.sum_mul, mul_assoc]

theorem innerH_rightScale_left (b v : RayVector) (q : Quaternion ℝ) :
    innerH (rightScale b q) v = star q * innerH b v := by
  simp only [innerH, rightScale, star_mul, mul_assoc, Finset.mul_sum]

theorem innerH_conj_symm (b v : RayVector) : star (innerH b v) = innerH v b := by
  calc
    star (innerH b v) = ∑ k, star (star (b k) * v k) :=
      star_sum Finset.univ (fun k => star (b k) * v k)
    _ = innerH v b := by simp only [innerH, star_mul, star_star]

theorem innerH_self (v : RayVector) : innerH v v = (rayNormSq v : Quaternion ℝ) := by
  change (∑ k, star (v k) * v k) = algebraMap ℝ (Quaternion ℝ) (∑ k, Quaternion.normSq (v k))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => Quaternion.star_mul_self (v k))

theorem rayNormSq_nonneg (v : RayVector) : 0 ≤ rayNormSq v :=
  Finset.sum_nonneg fun _ _ => Quaternion.normSq_nonneg

theorem rayNormSq_pos {v : RayVector} (hv : v ≠ 0) : 0 < rayNormSq v := by
  have h : ∃ k, v k ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  obtain ⟨k, hk⟩ := h
  have hk' : 0 < Quaternion.normSq (v k) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hk))
  have hnon : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ Quaternion.normSq (v i) :=
    fun _ _ => Quaternion.normSq_nonneg
  exact hk'.trans_le (Finset.single_le_sum hnon (Finset.mem_univ k))

theorem rayNormSq_rightScale (v : RayVector) (q : Quaternion ℝ) :
    rayNormSq (rightScale v q) = rayNormSq v * Quaternion.normSq q := by
  simp only [rayNormSq, rightScale, map_mul, Finset.sum_mul]

/-- A nonzero vector has a unit representative on its right quaternionic line. -/
theorem normalize_representative (v : RayVector) (hv : v ≠ 0) :
    ∃ q : Quaternion ℝ, q ≠ 0 ∧ Normalized (rightScale v q) := by
  let s := Real.sqrt (rayNormSq v)
  have hs : 0 < s := Real.sqrt_pos.2 (rayNormSq_pos hv)
  have hs2 : s ^ 2 = rayNormSq v := Real.sq_sqrt (rayNormSq_nonneg v)
  refine ⟨((s⁻¹ : ℝ) : Quaternion ℝ), ?_, ?_⟩
  · intro hz
    have hre := congrArg (fun a : Quaternion ℝ => a.re) hz
    change s⁻¹ = 0 at hre
    exact (inv_ne_zero hs.ne') hre
  · change rayNormSq (rightScale v _) = 1
    rw [rayNormSq_rightScale, Quaternion.normSq_coe, ← hs2, inv_pow]
    exact mul_inv_cancel₀ (pow_ne_zero _ hs.ne')

/-- The unbiasedness equation is independent of both nonzero right representatives. -/
theorem unbiased_rightScale_iff (b v : RayVector) {p q : Quaternion ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    Unbiased (rightScale b p) (rightScale v q) ↔ Unbiased b v := by
  have hp' : Quaternion.normSq p ≠ 0 := mt Quaternion.normSq_eq_zero.mp hp
  have hq' : Quaternion.normSq q ≠ 0 := mt Quaternion.normSq_eq_zero.mp hq
  simp only [Unbiased, innerH_rightScale_right, innerH_rightScale_left, map_mul,
    Quaternion.normSq_star, rayNormSq_rightScale]
  have he : (1 / 6 : ℝ) * (rayNormSq b * Quaternion.normSq p) *
          (rayNormSq v * Quaternion.normSq q) =
      (Quaternion.normSq p * ((1 / 6 : ℝ) * rayNormSq b * rayNormSq v)) *
          Quaternion.normSq q := by ring
  rw [he, mul_left_inj' hq', mul_right_inj' hp']

/-- A coordinate line and the all-ones line satisfy the homogeneous overlap equation. -/
theorem coordinate_uniform_unbiased :
    Unbiased (fun k => if k = 0 then 1 else 0) (fun _ => 1) := by
  norm_num [Unbiased, innerH, rayNormSq, Fin.sum_univ_succ]

inductive CayleyChart
  | east
  | west
  deriving DecidableEq, Repr

private def eastPoint (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩

/-- The East chart uses the right semicircle, the West chart its negative. -/
def cayley : CayleyChart → ℝ → ℂ
  | .east, t => eastPoint t
  | .west, t => -eastPoint t

private theorem east_unit (t : ℝ) : ‖eastPoint t‖ = 1 := by
  have hd : (1 + t ^ 2) ≠ 0 := by positivity
  have h : ‖eastPoint t‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [eastPoint]
    field_simp
    ring
  nlinarith [norm_nonneg (eastPoint t)]

theorem cayley_norm (c : CayleyChart) (t : ℝ) : ‖cayley c t‖ = 1 := by
  cases c with
  | east => exact east_unit t
  | west => simpa only [cayley, norm_neg] using east_unit t

private theorem east_preimage {u : ℂ} (hu : ‖u‖ = 1) (hx : 0 ≤ u.re) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, eastPoint t = u := by
  let t := u.im / (1 + u.re)
  have hd : 0 < 1 + u.re := by linarith
  have hy : |u.im| ≤ 1 := by simpa only [hu] using Complex.abs_im_le_norm u
  have hxy : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have ht : t * (1 + u.re) = u.im := div_mul_cancel₀ _ hd.ne'
  have hsq : t ^ 2 * (1 + u.re) = 1 - u.re := by
    apply mul_right_cancel₀ hd.ne'
    calc
      t ^ 2 * (1 + u.re) * (1 + u.re) = (t * (1 + u.re)) ^ 2 := by ring
      _ = (1 - u.re) * (1 + u.re) := by rw [ht]; nlinarith [hxy]
  have hprod : (1 + t ^ 2) * (1 + u.re) = 2 := by nlinarith [hsq]
  have htden : 1 + t ^ 2 ≠ 0 := by positivity
  refine ⟨t, ⟨(le_div_iff₀ hd).2 (by linarith [(abs_le.mp hy).1]),
                (div_le_iff₀ hd).2 (by linarith [(abs_le.mp hy).2])⟩, ?_⟩
  apply Complex.ext
  · change (1 - t ^ 2) / (1 + t ^ 2) = u.re
    exact (div_eq_iff htden).2 (by nlinarith [hsq])
  · change (2 * t) / (1 + t ^ 2) = u.im
    apply (div_eq_iff htden).2
    calc
      2 * t = ((1 + t ^ 2) * (1 + u.re)) * t := by rw [hprod]
      _ = (t * (1 + u.re)) * (1 + t ^ 2) := by ring
      _ = u.im * (1 + t ^ 2) := by rw [ht]

/-- Every unit phase has a chart representative, including the imaginary endpoints. -/
theorem cayley_surjective (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ c t, t ∈ Set.Icc (-1 : ℝ) 1 ∧ cayley c t = u := by
  by_cases h : 0 ≤ u.re
  · obtain ⟨t, ht, he⟩ := east_preimage hu h
    exact ⟨.east, t, ht, he⟩
  · have hneg : 0 ≤ (-u).re := by simpa only [Complex.neg_re, neg_nonneg] using (le_of_not_ge h)
    obtain ⟨t, ht, he⟩ := east_preimage (u := -u) (by simpa only [norm_neg] using hu) hneg
    exact ⟨.west, t, ht, by simp only [cayley, he, neg_neg]⟩

private theorem east_chord (t s : ℝ) :
    ‖eastPoint t - eastPoint s‖ ^ 2 =
      4 * (t - s) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) := by
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, eastPoint]
  field_simp
  ring

theorem cayley_chord_sq (c : CayleyChart) (t s : ℝ) :
    ‖cayley c t - cayley c s‖ ^ 2 =
      4 * (t - s) ^ 2 / ((1 + t ^ 2) * (1 + s ^ 2)) := by
  cases c with
  | east => exact east_chord t s
  | west =>
    change ‖-eastPoint t - -eastPoint s‖ ^ 2 = _
    rw [neg_sub_neg, norm_sub_rev]
    exact east_chord t s

theorem cayley_chord_sq_le (c : CayleyChart) (t s : ℝ) :
    ‖cayley c t - cayley c s‖ ^ 2 ≤ 4 * (t - s) ^ 2 := by
  rw [cayley_chord_sq]
  have h : 1 ≤ (1 + t ^ 2) * (1 + s ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg s, sq_nonneg (t * s)]
  exact div_le_self (by positivity) h

/-- The chart endpoints are shared, with the two opposite parameter orientations. -/
theorem cayley_endpoints :
    cayley .east 1 = Complex.I ∧ cayley .east (-1) = -Complex.I ∧
    cayley .west 1 = -Complex.I ∧ cayley .west (-1) = Complex.I := by
  constructor
  · apply Complex.ext <;> norm_num [cayley, eastPoint]
  constructor
  · apply Complex.ext <;> norm_num [cayley, eastPoint]
  constructor <;> apply Complex.ext <;> norm_num [cayley, eastPoint]

private theorem east_re_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ (eastPoint t).re := by
  have hmul := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1 + t by linarith [ht.1])
  exact div_nonneg (by nlinarith [hmul]) (by positivity)

/-- The overlap consists precisely of the two imaginary unit phases. -/
theorem cayley_overlap_iff (u : ℂ) :
    ((∃ t ∈ Set.Icc (-1 : ℝ) 1, cayley .east t = u) ∧
     (∃ s ∈ Set.Icc (-1 : ℝ) 1, cayley .west s = u)) ↔
      u = Complex.I ∨ u = -Complex.I := by
  constructor
  · rintro ⟨⟨t, ht, he⟩, ⟨s, hs, hw⟩⟩
    have hre₁ : 0 ≤ u.re := by rw [← he]; exact east_re_nonneg ht
    have hre₂ : u.re ≤ 0 := by
      rw [← hw]
      change -(eastPoint s).re ≤ 0
      exact neg_nonpos.mpr (east_re_nonneg hs)
    have hre := le_antisymm hre₂ hre₁
    have hun : ‖u‖ = 1 := he ▸ cayley_norm .east t
    have h := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply, hre, hun] at h
    have hz : (u.im - 1) * (u.im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · left
      apply Complex.ext
      · simpa only [Complex.I_re] using hre
      · simpa only [Complex.I_im] using sub_eq_zero.mp h₁
    · right
      apply Complex.ext
      · simpa only [Complex.neg_re, Complex.I_re, neg_zero] using hre
      · simp only [Complex.neg_im, Complex.I_im]
        linarith
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := cayley_endpoints
    rintro (rfl | rfl)
    · exact ⟨⟨1, by constructor <;> norm_num, h₁⟩, ⟨-1, by constructor <;> norm_num, h₄⟩⟩
    · exact ⟨⟨-1, by constructor <;> norm_num, h₂⟩, ⟨1, by constructor <;> norm_num, h₃⟩⟩

#print axioms innerH_add_right
#print axioms innerH_rightScale_right
#print axioms innerH_rightScale_left
#print axioms innerH_conj_symm
#print axioms innerH_self
#print axioms rayNormSq_nonneg
#print axioms rayNormSq_pos
#print axioms rayNormSq_rightScale
#print axioms normalize_representative
#print axioms unbiased_rightScale_iff
#print axioms coordinate_uniform_unbiased
#print axioms cayley_norm
#print axioms cayley_surjective
#print axioms cayley_chord_sq
#print axioms cayley_chord_sq_le
#print axioms cayley_endpoints
#print axioms cayley_overlap_iff

end

end MUBFullBridge.QuaternionicBridge
