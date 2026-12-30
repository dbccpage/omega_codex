import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliEigenvalue
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerInfinitesimalCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

theorem main : ArchimedeanModels.CapelliOperatorTranspose → ArchimedeanModels.CapelliOperatorPolynomial → ArchimedeanModels.CapelliEigenvalueViaKernels := by
  intro hW hP 𝕜 _ _ _ μ n l hμ
  haveI := hμ
  let P : ℂ → ℂ := fun u => (l.map (u + ·)).prod
  let Pr : (Mx n 𝕜 → ℂ) → (Mx n 𝕜 → ℂ) → ℂ → Prop := fun κ κ' u => IsSmoothCompactSupportKernel κ ∧ IsSmoothCompactSupportKernel κ' ∧
    ∀ f : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) f →
      GeneralLinearIntegral μ (fun x => κ x.val * capelli (MonoidHom.id _) u f x) = GeneralLinearIntegral μ fun x => κ' x.val * f x
  have key : ∀ κ κ' u, Pr κ κ' u → ∀ h : GL (Fin n) 𝕜 → ℂ, SmoothAt (MonoidHom.id _) h → ∀ g,
      Rb μ (MonoidHom.id _) (fun x => κ' x.val - P u * κ x.val) h g =
        GeneralLinearIntegral μ fun x => κ x.val * (capelli (MonoidHom.id _) u h (g * x) - P u * h (g * x)) := by
    intro κ κ' u ⟨h1, h2, h3⟩ h hh g
    have hs : Sm fun z => h (g * z) := smoothGL_mul_left hh g
    have hc : Continuous fun z => capelli (MonoidHom.id _) u (fun z => h (g * z)) z := continuous_of_smoothGL ((hP 𝕜 n _ hs).1 u)
    have e : ∀ x, capelli (MonoidHom.id _) u h (g * x) = capelli (MonoidHom.id _) u (fun z => h (g * z)) x :=
      fun x => cap_loc (MonoidHom.id _) u h g x
    simp only [e]
    rw [IG_mul_sub_mul μ h1.1 (continuous_of_smoothGL hs) hc, h3 _ hs]
    exact IG_sub_mul_mul μ h1.1 h2.1 (continuous_of_smoothGL hs) (P u)
  refine ⟨{F | ∃ κ κ' u, Pr κ κ' u ∧ F = fun x => κ' x.val - P u * κ x.val}, ?_, ?_⟩
  · rintro F ⟨κ, κ', u, ⟨h1, h2, -⟩, rfl⟩
    have t : IsSmoothCompactSupportKernel fun X => κ' X - P u * κ X := ⟨cpt_lin h1.1 h2.1 _, h2.2.sub (contDiff_const.mul h1.2)⟩
    exact ⟨admissibleKernel_of_compactSupport_matrix μ t.1, admissibleKernel_of_compactSupport_matrix μ (testFunction_conj t).1⟩
  · intro h hh
    constructor
    · rintro H F ⟨κ, κ', u, hp, rfl⟩ g
      rw [key κ κ' u hp h hh g]
      simp only [H, P, sub_self, mul_zero]
      simpa using groupIntegral_const_mul_left μ (fun _ => 0) 0
    · intro H u g
      have hs : Sm fun z => h (g * z) := smoothGL_mul_left hh g
      have hc : Continuous fun z => capelli (MonoidHom.id _) u (fun z => h (g * z)) z := continuous_of_smoothGL ((hP 𝕜 n _ hs).1 u)
      have e : ∀ x, capelli (MonoidHom.id _) u h (g * x) = capelli (MonoidHom.id _) u (fun z => h (g * z)) x :=
        fun x => cap_loc (MonoidHom.id _) u h g x
      have := testElement μ (fun x => capelli (MonoidHom.id _) u h (g * x) - P u * h (g * x))
        (by simp only [e]; exact hc.sub (continuous_const.mul (continuous_of_smoothGL hs))) (by
          intro κ hκ
          obtain ⟨κ', a1, a2, a3⟩ := hW 𝕜 μ n κ u hμ hκ.1 hκ.2
          rw [← key κ κ' u ⟨hκ, ⟨a1, a2⟩, a3⟩ h hh g]
          exact H _ ⟨κ, κ', u, ⟨hκ, ⟨a1, a2⟩, a3⟩, rfl⟩ g)
      simp only [mul_one] at this
      exact sub_eq_zero.1 this

end GeneralLinearForms.Proofs₂.WhittakerInfinitesimalCharacter
