import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.CountingMap

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {M : Finset (B.HPlace ka K)} {n : ℕ}

theorem selmerCountData_dvd_sum_smul_apply_sub (d : SelmerCountData ka K M n) (e : d.S → Fin n) (P : d.S) :
    (n : ℤ) ∣ (∑ Q, ((e Q : ℕ) : ℤ) • d.Da Q) P - ((e P : ℕ) : ℤ) := by
  have e1 : ((e P : ℕ) : ℤ) = ∑ Q : d.S, ((e Q : ℕ) : ℤ) * (if Q = P then 1 else 0) := by
    simp
  have e2 : (∑ Q, ((e Q : ℕ) : ℤ) • d.Da Q) P - ((e P : ℕ) : ℤ) =
      ∑ Q : d.S, ((e Q : ℕ) : ℤ) * (d.Da Q P - if Q = P then 1 else 0) := by
    rw [e1]
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
  rw [e2]
  exact Finset.dvd_sum fun Q _ => dvd_mul_of_dvd_right (d.hon Q P) _

theorem degHom_single₂ (P : B.HPlace ka K) (c : ℤ) :
    B.degHom ka K (Finsupp.single P c) = c * (P.deg : ℤ) := by
  change B.HDiv.deg (Finsupp.single P c) = _
  simp [B.HDiv.deg, Finsupp.sum_single_index]

theorem dvd_apply_of_deg_eq_one_of_degHom_eq_zero (D : B.HDiv ka K) (P0 : B.HPlace ka K) (hP0 : P0.deg = 1) (m : ℤ)
    (h : ∀ v, v ≠ P0 → m ∣ D v) (hd : B.degHom ka K D = 0) : m ∣ D P0 := by
  set R := D - Finsupp.single P0 (D P0) with hRdef
  have hR : ∀ v, m ∣ R v := by
    intro v
    by_cases hv : v = P0
    · subst hv; simp [hRdef]
    · simp only [hRdef, Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hv), sub_zero]
      exact h v hv
  have e := finsupp_eq_smul_of_forall_dvd R m hR
  have eD : D = Finsupp.single P0 (D P0) + R := by rw [hRdef]; abel
  rw [eD, map_add, e, map_zsmul, degHom_single₂, hP0] at hd
  refine ⟨-(B.degHom ka K (R.mapRange (fun z => z / m) (Int.zero_ediv m))), ?_⟩
  simp only [smul_eq_mul, Nat.cast_one, mul_one] at hd
  linarith

end G
end PadicSections
