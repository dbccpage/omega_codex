import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.CapelliTestFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_wk2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

theorem main : ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → ArchimedeanBounds.TestFunctionConvolutionTransfer → ArchimedeanBounds.CapelliOperatorSmoothEquivariant → ExactTransfers.WeakInfinitesimalCharacterOfSmooth := by
  intro hm wk kp cps 𝕜 _ n ν H _ j φ l hν hs hw
  borelize 𝕜
  have ct : ∀ g, Continuous fun x => φ (g * j x) := fun g => (cps 𝕜 n [] _ ((smoothAt_iff_forall_translate₂ j φ).1 hs g)).1
  refine ⟨hw.1, hs, fun u g => ?_⟩
  have c2 : Continuous fun x => capelli j u φ (g * j x) := by
    simp only [cap_loc]
    exact (cps 𝕜 n [] _ (cps 𝕜 n [u] _ ((smoothAt_iff_forall_translate₂ j φ).1 hs g)).2.1).1
  set P := (l.map (u + ·)).prod
  let D : GL (Fin n) 𝕜 → ℂ := fun x => capelli j u φ (g * j x) - P * φ (g * j x)
  have cD : Continuous D := c2.sub (continuous_const.mul (ct g))
  have e1 : D 1 = capelli j u φ g - P * φ g := by simp [D]
  rw [← sub_eq_zero, ← e1]
  by_contra h0
  obtain ⟨κ, hκ, κ1, κ2, κ3⟩ := (hm 𝕜 n).2 ν hν {x | ‖D x - D 1‖ < ‖D 1‖ / 2} ((isOpen_lt (cD.sub continuous_const).norm continuous_const).mem_nhds (by show ‖D 1 - D 1‖ < _; rw [sub_self, norm_zero]; exact half_pos (norm_pos_iff.2 h0)))
  have it : ∀ F : GL (Fin n) 𝕜 → ℂ, Continuous F → Integrable (fun x => (κ x : ℂ) * F x) ν := fun F hF => cci hν ⟨hκ.1.1.mul hF, hκ.1.2.mul_right⟩
  refine ne0 (w := κ) (by simpa using (cci hν hκ.1).re) (fun x => (κ1 x).1) (by rw [κ3]; exact one_pos) h0 (it D cD) (fun x hx => (κ2 (subset_tsupport _ hx)).le) ?_
  obtain ⟨κ', h⟩ := exists_capelliTestPair kp hν u hκ
  have e := ((((wk 𝕜 n ν H j φ l hν).2 hw).2 ct).2.1 _ hκ).2.2 u g
  rw [p2 j h ct, p1 j h hs] at e
  simp only [D, mul_sub, mul_left_comm _ P]
  rw [integral_sub (it _ c2) ((it _ (ct g)).const_mul P), integral_const_mul]
  exact sub_eq_zero.2 e

end GeneralLinearForms.Proofs₂.ExactTransfers_wk2
