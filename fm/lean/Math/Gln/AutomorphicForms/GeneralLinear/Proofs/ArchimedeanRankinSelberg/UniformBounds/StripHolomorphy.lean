import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.CountableZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.TwoBlockGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.OpenCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.OneParameterSubgroups
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformVerticalStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.TwoBlockSectionGrowth GeneralLinearForms.Proofs₂.CellWordDerivatives

variable {r : ℕ}

theorem blockEmbedding_succ_rank (x : GL (Fin r) ℝ) (Y : Fin r → Fin (r + 1 - r - 1) → ℝ) : hY (n := r + 1) x Y = up r.le_succ x := by
  unfold hY
  apply GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_eq
  ext a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [blockEmbedding_last_last₂]; simp
    · rw [up_lc]
      have : Fin.last r ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp [this]
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [up_cl]; simp
    · rw [up_cc]; simp

theorem integral_matrixMeasure_empty_columns₂ (μ : Measure ℝ) [SigmaFinite μ] (g : (Fin r → Fin (r + 1 - r - 1) → ℝ) → ℂ) (Y₀ : Fin r → Fin (r + 1 - r - 1) → ℝ) : ∫ Y, g Y ∂muM μ r (r + 1 - r - 1) = g Y₀ := by
  haveI : IsEmpty (Fin (r + 1 - r - 1)) := ⟨fun i => by have := i.2; omega⟩
  have h1 : (Measure.pi fun _ : Fin (r + 1 - r - 1) => μ) = Measure.dirac default := Measure.pi_of_empty _ _
  have hp : IsProbabilityMeasure (muM μ r (r + 1 - r - 1)) := by
    unfold muM; rw [h1]; infer_instance
  have hc : g = fun _ => g Y₀ := by funext Y; rw [Subsingleton.elim Y Y₀]
  rw [hc]; simp

theorem archDualZetaIntegrand_succ_eq (μ : Measure ℝ) [SigmaFinite μ] (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ) (s : ℂ) (x : GL (Fin r) ℝ) :
    archDualZetaIntegrand μ W W' s x = W (sg (r + 1) ^ r * up r.le_succ x) * W' x * mp x.val.det (s - (((r + 1 : ℕ) : ℂ) - r) / 2) := by
  unfold archDualZetaIntegrand
  rw [integral_matrixMeasure_empty_columns₂ μ _ (fun _ i => absurd i.2 (by omega)), blockEmbedding_succ_rank]

theorem differentiable_modulusPow_sub_real (t : ℝ) (c : ℂ) : Differentiable ℂ fun s : ℂ => mp t (s - c) := by
  unfold mp; fun_prop

theorem stripR (hinh : IntegralHolomorphicUnderMajorant) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (ν : Measure (GL (Fin r) ℝ)) (hν : NuK ν) (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ)
    (hW : Continuous W) (hW' : Continuous W') (a b : ℝ) (G : GL (Fin r) ℝ × (Fin r → ℝ) → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1 → ‖inI (archZetaIntegrand r.le_succ W W' s) p.1 p.2‖ ≤ G p) :
    DifferentiableOn ℂ (ze μ ν r.le_succ W W') {s | a < s.re ∧ s.re < b} ∧ ∃ C, ∀ s : ℂ, a < s.re → s.re < b → ‖ze μ ν r.le_succ W W' s‖ ≤ C := by
  have hU : IsOpen {s : ℂ | a < s.re ∧ s.re < b} := (hpR a).inter (hpL b)
  obtain ⟨-, h2, h3⟩ := hinh ℝ μ hμ r ν hν (fun s => archZetaIntegrand r.le_succ W W' s) _ G hU
    (fun s _ => ((hW.comp GeneralLinearForms.Proofs₂.OpenCellRestriction.cont_up).mul hW').mul (cmp _))
    (fun x => ((differentiable_modulusPow_sub_real _ _).const_mul _).differentiableOn) hG (fun s hs p hp => hb s hs.1.le hs.2.le p hp)
  exact ⟨h2, _, fun s h1 h2' => h3 s ⟨h1, h2'⟩⟩

theorem stripL (hinh : IntegralHolomorphicUnderMajorant) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (ν : Measure (GL (Fin r) ℝ)) (hν : NuK ν) (W : GL (Fin (r + 1)) ℝ → ℂ) (W' : GL (Fin r) ℝ → ℂ)
    (hW : Continuous W) (hW' : Continuous W') (a b : ℝ) (G : GL (Fin r) ℝ × (Fin r → ℝ) → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ∀ p, IsUnitaryGL p.1 → ‖inI (archDualZetaIntegrand μ W W' s) p.1 p.2‖ ≤ G p) :
    DifferentiableOn ℂ (zd μ ν W W') {s | a < s.re ∧ s.re < b} ∧ ∃ C, ∀ s : ℂ, a < s.re → s.re < b → ‖zd μ ν W W' s‖ ≤ C := by
  have hU : IsOpen {s : ℂ | a < s.re ∧ s.re < b} := (hpR a).inter (hpL b)
  have he : ∀ s, archDualZetaIntegrand μ W W' s = fun x => W (sg (r + 1) ^ r * up r.le_succ x) * W' x * mp x.val.det (s - (((r + 1 : ℕ) : ℂ) - r) / 2) := fun s => funext fun x => archDualZetaIntegrand_succ_eq μ W W' s x
  obtain ⟨-, h2, h3⟩ := hinh ℝ μ hμ r ν hν (fun s => archDualZetaIntegrand μ W W' s) _ G hU
    (fun s _ => by
      rw [he]
      exact ((hW.comp (continuous_const.mul GeneralLinearForms.Proofs₂.OpenCellRestriction.cont_up)).mul hW').mul (cmp _))
    (fun x => by
      simp only [he]
      exact ((differentiable_modulusPow_sub_real _ _).const_mul _).differentiableOn) hG (fun s hs p hp => hb s hs.1.le hs.2.le p hp)
  exact ⟨h2, _, fun s h1 h2' => h3 s ⟨h1, h2'⟩⟩

theorem drg (P : Multiset ℂ) : Differentiable ℂ (rg P) := by
  induction P using Multiset.induction with
  | empty => unfold rg; simp
  | cons a P ih =>
    have : rg (a ::ₘ P) = fun s => (Gammaℂ (s + a))⁻¹ * rg P s := by funext s; simp [rg]
    rw [this]
    exact (Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add_const a)).mul ih

theorem msb (P : Multiset ℂ) : ∃ R : ℝ, ∀ x ∈ P, ‖x‖ ≤ R := by
  induction P using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons a P ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨max R ‖a‖, fun x hx => ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_max_right _ _
    · exact le_trans (hR x hx) (le_max_left _ _)

end GeneralLinearForms.Proofs₂.UniformVerticalStripBound
