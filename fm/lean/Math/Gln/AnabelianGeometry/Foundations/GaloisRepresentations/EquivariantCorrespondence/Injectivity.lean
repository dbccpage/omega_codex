import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.MatrixStatement
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem correspondence_matrix_correction_of_commuting_matrix (hLA : LA) (hP : ExistsCorrespondenceCommutingMatrix) : ExistsCorrespondenceMatrixCorrection := by
  intro hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG hA0
  obtain ⟨φ, Φ, Q, J, g, g', ψ, hCr, hΦ, hRs, hRs', hFu, hψ0, hψ, hgn, hgs, hcomm⟩ :=
    hP hND hSR l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hG hA0
  have hint : IsIntegral ℚ_[l] θ := by
    by_contra h
    obtain ⟨P, hPm, hPe, -⟩ := hLo.ir
    rw [minpoly.eq_zero h] at hPe
    exact (hPm.map (Int.castRingHom ℚ_[l])).ne_zero hPe
  have hG' : ∀ σ, IsIsometryFixingField k σ → (ρ σ).det = chi σ ∧ T.m (τ σ) * A = A * ρ σ ∧ T.m (τ σ) * T.mt a = T.mt a * T.m (τ σ) ∧
      ∀ n, T'.m (τ' σ) * B n = B n * ρ σ := fun σ hσ =>
    ⟨(hG σ hσ).1, (hG σ hσ).2.1, hLo.cm σ hσ, (hG σ hσ).2.2.2⟩
  obtain ⟨-, -, h3⟩ := hLA l Ω F X k τ τ' T T' a a' θ N d A B ρ g g' hint hN hA0 hA hSp hG' hRs hRs' hFu
  obtain ⟨⟨c, hc⟩, hinj⟩ := h3 ψ (Φ * Q) hψ0 hψ hgn hgs
  refine ⟨φ, Φ, Q.map (algebraMap ℚ_[l] ℂ_[l]), J, c, hCr, hΦ, ?_, ?_, hcomm⟩
  · rw [← Matrix.map_mul]; exact hc
  · intro v hv h0; rw [← Matrix.map_mul] at h0; exact hinj v hv h0
end PadicSections.G.LocalCurveModels
