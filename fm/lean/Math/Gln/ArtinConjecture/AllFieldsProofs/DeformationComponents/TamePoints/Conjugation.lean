import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.TameExtension
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.LatticeConjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem tamePoint_conjugation : ST.compactRepConjugation (p := p) := by
  intro n E H₁ H₂ ρ hfd hres hc hle hρ hval hkill
  haveI := hfd
  obtain ⟨t, k, X, htk, hXe, hX⟩ := PGroupStableFlag.conj_small2 (E := E) hres hc hle hρ hval hkill
  refine ⟨t, k, X, htk, hXe, ⟨fun a b => ?_, ?_, fun s i j => hX s.1 s.2 i j⟩⟩
  · change (X⁻¹ * ρ (a.1 * b.1) * X).val = (X⁻¹ * ρ a.1 * X).val * (X⁻¹ * ρ b.1 * X).val
    rw [← Units.val_mul, hρ.2.1 a.1 (hle a.2) b.1 (hle b.2)]
    congr 1
    group
  · have h0 : Continuous fun s : H₂ => (ρ s.1).val :=
      continuousOn_iff_continuous_domRestrict.1 (hρ.2.2.mono hle)
    have h3 : Continuous fun s : H₂ =>
        (X⁻¹ : GL (Fin (n + 1)) (PadicAlgCl p)).val * (ρ s.1).val * X.val :=
      (continuous_const.matrix_mul h0).matrix_mul continuous_const
    refine h3.congr fun s => ?_
    simp [Units.val_mul]

end ArtinAllFieldsProofs.CrystallinePath
