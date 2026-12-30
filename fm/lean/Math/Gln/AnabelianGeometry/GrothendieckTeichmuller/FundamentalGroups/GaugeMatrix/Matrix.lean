import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Instances.Matrix

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem denseRange_intCast_profinite : DenseRange (Int.cast : ℤ → ProfiniteIntegerRing₂) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hs⟩ := hU
  have hk : ∀ p : Nat.Primes, ∃ k : ℕ, ∀ y : ℤ_[p], ((p : ℕ) : ℤ_[p]) ^ k ∣ x p - y → y ∈ t p := by
    intro p
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (ht p)
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, fun y hy => hb ?_⟩
    rw [Metric.mem_ball', dist_eq_norm]
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (Ideal.mem_span_singleton.2 hy)).trans_lt hk
  choose k hk using hk
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset (fun p : Nat.Primes => (x p).appr (k p))
    (fun p => (p : ℕ) ^ k p) hI.toFinset (fun p _ => pow_ne_zero _ p.2.ne_zero)
    (fun p _ q _ h => Nat.Coprime.pow _ _
      ((Nat.coprime_primes p.2 q.2).2 fun e => h (Subtype.ext e)))
  refine ⟨((n : ℤ) : ProfiniteIntegerRing₂), hs fun p hp => hk p _ ?_, (n : ℤ), rfl⟩
  obtain ⟨c, hc⟩ := (hn p (hI.mem_toFinset.2 hp)).dvd
  have hc' := congrArg (Int.cast : ℤ → ℤ_[p]) hc
  push_cast at hc'
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec (k p) (x p))
  refine ⟨d + c, ?_⟩
  have e : (((n : ℤ) : ProfiniteIntegerRing₂) p) = (n : ℤ_[p]) := by simp
  rw [e]
  linear_combination hd + hc'

private theorem loc {R : Type} [CommRing R] [IsLocalRing R] (a b c x y : R) (h : a - 1 = 2 * c)
    (h1 : a * x + b * y = 1) : ∃ t, IsUnit (a + 2 * t * b) := by
  by_cases ha : IsUnit a
  · exact ⟨0, by simpa using ha⟩
  have h2 : IsUnit (2 : R) := by
    have : IsUnit (a + 2 * (-c)) := by
      rw [show a + 2 * (-c) = 1 by linear_combination h]; exact isUnit_one
    exact isUnit_of_mul_isUnit_left
      ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).resolve_left ha)
  have hb : IsUnit b := by
    have : IsUnit (a * x + b * y) := h1 ▸ isUnit_one
    exact isUnit_of_mul_isUnit_left
      ((IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).resolve_left
        fun h => ha (isUnit_of_mul_isUnit_left h))
  have : IsUnit ((a + 2 * 1 * b) + -a) := by
    rw [show (a + 2 * 1 * b) + -a = 2 * b by ring]; exact h2.mul hb
  exact ⟨1, (IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).resolve_right
    fun h => ha (by simpa using h.neg)⟩

private theorem mem_cl (t s r : ProfiniteIntegerRing₂) :
    (!![1 + 4 * s * r, 2 * s; 2 * t + 2 * r * (4 * t * s + 1), 4 * t * s + 1] : M2) ∈
      closure {h : M2 | ∃ γ : SL(2, ℤ), G2 γ ∧ h = γ.1.map Int.cast} := by
  refine denseRange_intCast_profinite.induction_on₃ (p := fun t s r : ProfiniteIntegerRing₂ =>
    (!![1 + 4 * s * r, 2 * s; 2 * t + 2 * r * (4 * t * s + 1), 4 * t * s + 1] : M2) ∈
      closure {h : M2 | ∃ γ : SL(2, ℤ), G2 γ ∧ h = γ.1.map Int.cast}) ?_ ?_ t s r
  · refine isClosed_closure.preimage (continuous_matrix fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · intro t s r
    refine subset_closure ⟨⟨!![1 + 4 * s * r, 2 * s; 2 * t + 2 * r * (4 * t * s + 1), 4 * t * s + 1],
      by rw [det_fin_two_of]; ring⟩, fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact ⟨2 * s * r, by simp; ring⟩
      · exact ⟨s, by simp⟩
      · exact ⟨t + r * (4 * t * s + 1), by simp; ring⟩
      · exact ⟨2 * t * s, by simp; ring⟩
    · refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp

theorem re_mat (g : M2) (hu : IsUnit g) (h2 : ∀ i j, (2 : ProfiniteIntegerRing₂) ∣ g i j - (1 : M2) i j) :
    ∃ h ∈ closure {h : M2 | ∃ γ : SL(2, ℤ), G2 γ ∧ h = γ.1.map Int.cast},
      (![1, 1] : Fin 2 → ProfiniteIntegerRing₂) ᵥ* (g * h) = ![1, 1] := by
  obtain ⟨k, hk⟩ := hu.exists_right_inv
  obtain ⟨c0, h0⟩ := h2 0 0
  obtain ⟨c1, h1⟩ := h2 1 0
  obtain ⟨d0, e0⟩ := h2 0 1
  obtain ⟨d1, e1⟩ := h2 1 1
  have k0 := congrFun (congrFun hk 0) 0
  have k1 := congrFun (congrFun hk 1) 0
  rw [mul_apply, Fin.sum_univ_two] at k0 k1
  rw [one_apply_eq] at h0 e1 k0
  rw [one_apply_ne (by decide)] at h1 e0 k1
  have ha : (g 0 0 + g 1 0) - 1 = 2 * (c0 + c1) := by linear_combination h0 + h1
  have hb : (g 0 1 + g 1 1) - 1 = 2 * (d0 + d1) := by linear_combination e0 + e1
  have hab : (g 0 0 + g 1 0) * k 0 0 + (g 0 1 + g 1 1) * k 1 0 = 1 := by
    linear_combination k0 + k1
  have hv : (![1, 1] : Fin 2 → ProfiniteIntegerRing₂) ᵥ* g = ![g 0 0 + g 1 0, g 0 1 + g 1 1] := by
    funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  generalize g 0 0 + g 1 0 = a at *
  generalize g 0 1 + g 1 1 = b at *
  generalize c0 + c1 = c at *
  generalize d0 + d1 = d at *
  choose t ht using fun p => loc (a p) (b p) (c p) (k 0 0 p) (k 1 0 p) (congrFun ha p)
    (congrFun hab p)
  obtain ⟨w, hw⟩ := (show IsUnit (a + 2 * (t : ProfiniteIntegerRing₂) * b) from Pi.isUnit_iff.2 ht).exists_right_inv
  obtain ⟨s, hs⟩ : ∃ s : ProfiniteIntegerRing₂, b + 2 * s * (a + 2 * t * b) = 1 :=
    ⟨-d * w, by linear_combination hb - 2 * d * hw⟩
  obtain ⟨r, hr⟩ : ∃ r : ProfiniteIntegerRing₂, a + 2 * t * b + 2 * r = 1 :=
    ⟨-c - t * b, by linear_combination ha⟩
  refine ⟨_, mem_cl t s r, ?_⟩
  rw [← vecMul_vecMul, hv]
  funext i
  fin_cases i
  · simp [vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination hr + 2 * r * hs
  · simp [vecMul, dotProduct, Fin.sum_univ_two]
    linear_combination hs

end PadicSections.GrothendieckTeichmullerTheory.R
