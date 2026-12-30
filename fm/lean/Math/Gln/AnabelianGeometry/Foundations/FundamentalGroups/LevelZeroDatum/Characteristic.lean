import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G

theorem datum_natCast_char_eq_zero {p l : ℕ} [Fact p.Prime] {ka K : Type} [Field ka] [CharP ka p] [Field K]
    [Algebra ka K] (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) : (p : D.Om) = 0 := by
  by_contra h0
  obtain ⟨hDen, -, hEv, -, -⟩ := hR
  obtain ⟨-, hcov, -, -, hev⟩ := hEv
  obtain ⟨i, hi⟩ := hcov ((p : D.Om)⁻¹)
  obtain ⟨S, hS, hu⟩ := hev i
  obtain ⟨-, -, hden⟩ := hDen
  obtain ⟨u, hu1, hu2, -⟩ :=
    hden ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance 1 S hS
  obtain ⟨h1, hadd, -⟩ := hu u hu1 hu2
  have hz : D.ev i u 0 = 0 := by
    have := (hadd 0 (D.R i).zero_mem 0 (D.R i).zero_mem).1
    simp only [add_zero] at this
    exact left_eq_add.mp this
  have key : ∀ n : ℕ, D.ev i u (n : D.Om) = (n : HE.Cl K) := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Nat.cast_succ, (hadd _ (natCast_mem (D.R i) _) _ (D.R i).one_mem).1, ih, h1, Nat.cast_succ]
  have hpK : (p : HE.Cl K) = 0 := by
    have hK : (p : K) = 0 := by
      rw [← map_natCast (algebraMap ka K), CharP.cast_eq_zero, map_zero]
    rw [← map_natCast (algebraMap K (HE.Cl K)), hK, map_zero]
  have hm := (hadd (p : D.Om) (natCast_mem (D.R i) p) _ hi).2
  rw [mul_inv_cancel₀ h0, h1, key, hpK, zero_mul] at hm
  exact one_ne_zero hm

end G
end PadicSections

end
