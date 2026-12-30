import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.Norm

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

def repSet (C : KCurve K F f) : Set F :=
  {h | ∃ p q r : K[X], aeval C.x r ≠ 0 ∧ h = (aeval C.x p + aeval C.x q * C.y) / aeval C.x r}

theorem repSet_mul (C : KCurve K F f) {a b : F} (ha : a ∈ repSet C) (hb : b ∈ repSet C) :
    a * b ∈ repSet C := by
  obtain ⟨p1, q1, r1, h1, rfl⟩ := ha
  obtain ⟨p2, q2, r2, h2, rfl⟩ := hb
  refine ⟨p1 * p2 + q1 * q2 * f, p1 * q2 + p2 * q1, r1 * r2, by simpa using mul_ne_zero h1 h2, ?_⟩
  rw [div_mul_div_comm]
  congr 1
  · simp only [map_add, map_mul, ← C.eq]; ring
  · simp

theorem repSet_add (C : KCurve K F f) {a b : F} (ha : a ∈ repSet C) (hb : b ∈ repSet C) :
    a + b ∈ repSet C := by
  obtain ⟨p1, q1, r1, h1, rfl⟩ := ha
  obtain ⟨p2, q2, r2, h2, rfl⟩ := hb
  refine ⟨p1 * r2 + p2 * r1, q1 * r2 + q2 * r1, r1 * r2, by simpa using mul_ne_zero h1 h2, ?_⟩
  rw [div_add_div _ _ h1 h2]
  congr 1
  · simp only [map_add, map_mul]; ring
  · simp

theorem repSet_inv [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    {a : F} (ha : a ∈ repSet C) : a⁻¹ ∈ repSet C := by
  obtain ⟨p, q, r, h1, rfl⟩ := ha
  by_cases hs : aeval C.x p + aeval C.x q * C.y = 0
  · refine ⟨0, 0, 1, by simp, ?_⟩
    rw [hs]; simp
  · refine ⟨r * p, -(r * q), p ^ 2 - q ^ 2 * f, norm_ne_zero C hf hd hs, ?_⟩
    have hc := conj_ne_zero C hf hd hs
    rw [← norm_eq, inv_div]
    field_simp
    simp only [map_neg, map_mul]; ring

theorem repSet_alg (C : KCurve K F f) (c : K) : algebraMap K F c ∈ repSet C :=
  ⟨Polynomial.C c, 0, 1, by simp, by simp⟩

def repField [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree) :
    IntermediateField K F where
  carrier := repSet C
  mul_mem' := repSet_mul C
  add_mem' := repSet_add C
  algebraMap_mem' := repSet_alg C
  inv_mem' := fun _ ha => repSet_inv C hf hd ha

theorem rep [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (h : F) : ∃ p q r : K[X], aeval C.x r ≠ 0 ∧
      h = (aeval C.x p + aeval C.x q * C.y) / aeval C.x r := by
  have hle : IntermediateField.adjoin K ({C.x, C.y} : Set F) ≤ repField C hf hd := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact ⟨X, 0, 1, by simp, by simp⟩
    · exact ⟨0, 1, 1, by simp, by simp⟩
  rw [C.gen] at hle
  exact hle (IntermediateField.mem_top (x := h))

end HyperellipticPrincipalDivisors
end K
end PadicSections
