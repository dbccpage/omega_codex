import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.RealNets
import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField Matrix Module
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

section inf
variable {k : Type} [Field k] [NumberField k] (n : ℕ)

theorem inv_bd (p : GL (Fin n) (EE k)) (hp : ‖p.val - 1‖ ≤ 1 / 2) :
    ‖(p⁻¹).val‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ := by
  have e : (p⁻¹).val = 1 - (p.val - 1) * (p⁻¹).val := by
    rw [Matrix.sub_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]; abel
  have h1 : ‖(p⁻¹).val‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2 * ‖(p⁻¹).val‖ := by
    calc ‖(p⁻¹).val‖ = ‖1 - (p.val - 1) * (p⁻¹).val‖ := by rw [← e]
      _ ≤ ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + ‖(p.val - 1) * (p⁻¹).val‖ := norm_sub_le _ _
      _ ≤ _ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  linarith

theorem inf_net : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ F : Finset (GL (Fin n) (EE k)),
    (F.card : ℝ) * ε ^ finrank ℝ (Matrix (Fin n) (Fin n) (EE k)) ≤ C ∧
    ∀ h : GL (Fin n) (EE k), ‖h.val - 1‖ ≤ 1 / 2 → ∃ p ∈ F, ‖(p⁻¹ * h).val - 1‖ ≤ ε := by
  set N1 := ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖
  set D := finrank ℝ (Matrix (Fin n) (Fin n) (EE k))
  have hN1 : 0 ≤ N1 := norm_nonneg _
  set R := N1 + 1 / 2
  refine ⟨(3 * R * (2 * N1 + 1)) ^ D, by positivity, fun ε hε hε2 => ?_⟩
  set δ := ε / (2 * N1 + 1)
  have hδ : 0 < δ := by positivity
  have hδε : δ ≤ ε := div_le_self hε.le (by linarith)
  set X : Set (Matrix (Fin n) (Fin n) (EE k)) := {A | ∃ u : GL (Fin n) (EE k), u.val = A ∧ ‖A - 1‖ ≤ 1 / 2}
  have hX : ∀ A ∈ X, ‖A‖ ≤ R := by
    rintro A ⟨u, -, hA⟩
    calc ‖A‖ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + N1 := norm_add_le _ _
      _ ≤ R := by simp only [R]; linarith
  obtain ⟨F0, hF0X, hF0c, hF0⟩ := net hδ (by simp only [R]; linarith) X hX
  let ch : Matrix (Fin n) (Fin n) (EE k) → GL (Fin n) (EE k) := fun A => if h : ∃ u : GL (Fin n) (EE k), u.val = A then h.choose else 1
  refine ⟨F0.image ch, ?_, fun h hh => ?_⟩
  · have hc : ((F0.image ch).card : ℝ) ≤ (3 * R / δ) ^ D := (Nat.cast_le.2 Finset.card_image_le).trans hF0c
    calc ((F0.image ch).card : ℝ) * ε ^ D ≤ (3 * R / δ) ^ D * ε ^ D := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (3 * R * (2 * N1 + 1)) ^ D := by
        rw [← mul_pow]; congr 1; simp only [δ]; field_simp
  · obtain ⟨A, hA, hhA⟩ := hF0 h.val ⟨h, rfl, hh⟩
    obtain ⟨u, hu, hA1⟩ := hF0X A hA
    have hex : ∃ u : GL (Fin n) (EE k), u.val = A := ⟨u, hu⟩
    set p := ch A
    have hp : p.val = A := by simp only [p, ch, dif_pos hex]; exact hex.choose_spec
    refine ⟨p, Finset.mem_image_of_mem _ hA, ?_⟩
    have e : (p⁻¹ * h).val - 1 = (p⁻¹).val * (h.val - p.val) := by
      rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hpi := inv_bd n p (by rw [hp]; exact hA1)
    rw [e]
    calc ‖(p⁻¹).val * (h.val - p.val)‖ ≤ ‖(p⁻¹).val‖ * ‖h.val - p.val‖ := norm_mul_le _ _
      _ ≤ (2 * N1) * δ := by
        rw [hp]; exact mul_le_mul hpi hhA.le (norm_nonneg _) (by positivity)
      _ ≤ ε := by
        simp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
end inf

end GeneralLinearForms.Proofs₂.NeighbourhoodVolumeLowerBound
