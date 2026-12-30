import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_P3 → RankStepLeftIntegral → RankStepFirstIteratedIntegral → RankStepSecondIteratedIntegral → RankInductionStep₂ := by
  intro hP3 ha hb hc 𝕜 _ _ _ μ hSD n r h W hW ih kL kR hk a g
  have hμ := hSD.1
  rw [ha 𝕜 μ hμ n r h 1 W kL hW (fun i => (hk i).1) a g]
  have e1 : ∀ b' : Tri r → 𝕜, ∫ p, L3 W (kL 0) (a 0) ((sg n)⁻¹ * up (by omega) (lw b') * sg n * g) r p ∂μ.prod (Measure.pi fun _ => μ) =
      ∫ p, R3 W (kR 0) (a 0) ((sg n)⁻¹ * up (by omega) (lw b') * sg n * g) r p ∂μ.prod (Measure.pi fun _ => μ) := fun b' =>
    (hP3 𝕜 μ hSD n W (kL 0) (kR 0) hW (hk 0).1 (hk 0).2.1 (hk 0).2.2 r (by omega) (a 0) _).2.2
  simp_rw [e1]
  rw [hb 𝕜 μ hμ n r h 1 W kL (kR 0) hW (fun i => (hk i).1) (hk 0).2.1 a g]
  have e2 : ∀ p : 𝕜 × (Fin (n - 2 - r) → 𝕜), ∫ b', L4 (by omega) W (fun i => kL i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) b' ∂(Measure.pi fun _ => μ) =
      ∫ q, R4 W (fun i => kR i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) q ∂((Measure.pi fun _ => μ).prod (muM μ r (n - r - 1))) := fun p =>
    ih (fun i => kL i.succ) (fun i => kR i.succ) (fun i => hk i.succ) (fun i => a i.succ) _
  simp_rw [e2]
  exact hc 𝕜 μ hμ n r h 1 W kR hW (fun i => (hk i).2.1) a g

end GeneralLinearForms.Proofs₂.TriangularInductiveStep
