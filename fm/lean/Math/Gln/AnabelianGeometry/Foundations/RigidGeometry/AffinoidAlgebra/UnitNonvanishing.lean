import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AffinoidAlgebra.DiscFields
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem co_mul_congr_left {a a' : K} (h : K) (j : Fin (r + 1)) (e : L.co a j = L.co a' j) :
    L.co (a * h) j = L.co (a' * h) j := by
  funext n
  have h1 := L.mu a h j n
  have h2 := L.mu a' h j n
  rw [e] at h1
  exact h1.unique h2

theorem co_mul_congr_right (a : K) {h h' : K} (j : Fin (r + 1)) (e : L.co h j = L.co h' j) :
    L.co (a * h) j = L.co (a * h') j := by
  rw [mul_comm a h, mul_comm a h']; exact co_mul_congr_left L a j e

theorem co_mul_eq_zero_of_left {a : K} (h : K) (j : Fin (r + 1)) (e : L.co a j = 0) : L.co (a * h) j = 0 := by
  have := co_mul_congr_left L h j (a' := 0) (by rw [e, map_zero]; rfl)
  rw [this, zero_mul, map_zero]; rfl

theorem co_mul_eq_zero_of_right (a : K) {h : K} (j : Fin (r + 1)) (e : L.co h j = 0) : L.co (a * h) j = 0 := by
  rw [mul_comm]; exact co_mul_eq_zero_of_left L a j e

theorem co_ne_zero_of_isUnit {u : K} (hu : IsUnit u) (j : Fin (r + 1)) : L.co u j ≠ 0 := by
  intro e
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
  have h1 := co_mul_eq_zero_of_left L v j e
  rw [hv] at h1
  have := congrFun h1 0
  rw [laurent_co_one] at this
  simp at this

theorem co_const_mul (s : ℂ_[l]) (z : K) (j : Fin (r + 1)) (n : ℤ) : L.co (L.c s * z) j n = s * L.co z j n := by
  rw [co_mul_of_single_support L j 0 (fun i hi => by rw [L.cs, if_neg hi]) n, L.cs, if_pos rfl, sub_zero]

theorem co_pow_mul_congr {a a' : K} (h : K) (j : Fin (r + 1)) (e : L.co a j = L.co a' j) (m : ℕ) :
    L.co (a ^ m * h) j = L.co (a' ^ m * h) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, co_mul_congr_left L _ j e, co_mul_congr_right L a' j ih]
end
end PadicSections.G.LocalCurveModels
