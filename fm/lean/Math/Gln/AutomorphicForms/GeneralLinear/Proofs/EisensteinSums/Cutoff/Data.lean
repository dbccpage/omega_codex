import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.CutoffDataExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Cutoff.Main

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → CutoffDataInductionStep → CutoffDataExists := by
  intro hq hb _ _ h1 k _ _ n c S M₀ l₀ l hc hl hn hS h0
  have key : ∀ d, l₀ + d < n → ∃ μ M U, UnipotentCutoffData (n := n) c S M₀ l₀ (l₀ + d) μ M U := by
    intro d
    induction d with
    | zero => intro _; exact GeneralLinearForms.Proofs₂.EisensteinCutoff.base hq (hb k) c S M₀ l₀ h0
    | succ d ih =>
      intro hd
      obtain ⟨μ, M, U, D⟩ := ih (by omega)
      exact h1 k n c S M₀ l₀ (l₀ + d) μ M U hc (by omega) (by omega) hS D
  obtain ⟨μ, M, U, D⟩ := key (l - l₀) (by omega)
  rw [Nat.add_sub_cancel' hl] at D
  exact ⟨μ, M, U, D⟩

end GeneralLinearForms.Proofs₂.CutoffData
