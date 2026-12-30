import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.CasimirOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.TranslatePullback

open RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceRealGroupPullback
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.Proofs₂.TranslatePullback

variable {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H)

theorem lap_T (g : H) (Φ : H → ℂ) (h : GL (Fin n) ℝ) :
    glLaplacian (MonoidHom.id (GL (Fin n) ℝ)) (T j g Φ) h = glLaplacian j Φ (g * j h) := by
  simp only [glLaplacian, dE_translatePullback]
  rfl

theorem main : GeneralLinearForms.LaplaceEigenvalues.LaplaceEigenvalueReductionAlongMap := by
  intro n H _ j Φ c
  constructor
  · rintro ⟨hs, hk⟩ g
    exact ⟨(smoothAt_iff_forall_translate j Φ).mp hs g, fun h => by
      rw [show (fun h => Φ (g * j h)) = T j g Φ from rfl, lap_T, hk]; rfl⟩
  · intro hh
    refine ⟨(smoothAt_iff_forall_translate j Φ).mpr fun g => (hh g).1, fun g => ?_⟩
    have := (hh g).2 1
    rw [show (fun h => Φ (g * j h)) = T j g Φ from rfl, lap_T] at this
    simpa [T] using this

end GeneralLinearForms.Proofs₂.LaplaceRealGroupPullback
