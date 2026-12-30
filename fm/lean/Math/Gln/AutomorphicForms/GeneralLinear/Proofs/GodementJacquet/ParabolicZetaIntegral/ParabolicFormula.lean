import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.FiniteExpansion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem step5 (μ : Measure K) [SigmaFinite μ] (Kp : ∀ n, Subgroup (GL (Fin n) K)) (Ts : ∀ n, Set (Mx n K → ℂ))
    (hL : Lc μ Kp Ts) {i l : ℕ} (hbl : BlockMatrixIdentities K i l) (ν : Measure (GL (Fin (i + l)) K)) (hν : IsHaarProbabilityOn (Kp (i + l)) ν) (c : ℝ)
    (hip : ((PP μ i l).prod ν).map (fun x => (of.symm (bm x.1.1 x.1.2.1 x.1.2.2 * x.2.val) : Mx (i + l) K)) =
      ENNReal.ofReal c • muM μ (i + l) (i + l))
    (hex : ∀ f : GL (Fin (i + l)) K → ℂ, Continuous f → Measurable (ex0 f)) (r : ℕ) (σn σi σl : ℝ)
    (hσn : ∀ σ ≥ σn, ∀ Ψ : Mx (i + l) K → ℂ, Measurable Ψ → (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) →
      Integrable (fun x => ex0 (fun y => (sz y : ℂ) ^ r) x * Ψ x * Real.exp (σ * Real.log ‖(of x).det‖)) (muM μ (i + l) (i + l)))
    (hσi : ∀ σ ≥ σi, ∀ Ψ : Mx i K → ℂ, Measurable Ψ → (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) →
      Integrable (fun x => ex0 (fun y => (sz y : ℂ) ^ r) x * Ψ x * Real.exp (σ * Real.log ‖(of x).det‖)) (muM μ i i))
    (hσl : ∀ σ ≥ σl, ∀ Ψ : Mx l K → ℂ, Measurable Ψ → (∀ N : ℕ, ∃ C, ∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ C) →
      Integrable (fun x => ex0 (fun y => (sz y : ℂ) ^ r) x * Ψ x * Real.exp (σ * Real.log ‖(of x).det‖)) (muM μ l l))
    (Φ : GL (Fin (i + l)) K → ℂ) (B : ℝ) (hΦ : IsContinuousModerateGrowth r B Φ) (hinv : ∀ (u : Blk (i + l) i → K) x, Φ (uni u * x) = Φ x)
    (Ψ0 : Mx (i + l) K → ℂ) (hΨ0 : Ψ0 ∈ Ts (i + l)) (M : ℕ) (AA : Fin M → Mx i K → ℂ) (DD : Fin M → Mx l K → ℂ)
    (hAD : ∀ m, AA m ∈ Ts i ∧ DD m ∈ Ts l) (hblk : ∀ a d, ∫ y, Ψ0 (bm a y d) ∂muM μ i l = ∑ m, AA m a * DD m d)
    (s : ℂ) (hs : max σn (max σi σl) < s.re - (((i + l : ℕ) : ℝ) + 1) / 2) :
    Integrable (fun p => zf Φ Ψ0 s (blockTripleMatrix p)) (PP μ i l) ∧ ∫ p, zf Φ Ψ0 s (blockTripleMatrix p) ∂PP μ i l =
      ∑ m, LocalGodementJacquetZeta μ (MonoidHom.id _) (DD m) (fun d => LocalGodementJacquetZeta μ (MonoidHom.id _) (AA m) (fun a => Φ (bl a d)) (s - l / 2) 1) (s + i / 2) 1 := by
  have h1 : σn ≤ s.re - (((i + l : ℕ) : ℝ) + 1) / 2 := ((le_max_left _ _).trans_lt hs).le
  have h2 : σi ≤ s.re - (((i + l : ℕ) : ℝ) + 1) / 2 := (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs).le
  have h3 : σl ≤ s.re - (((i + l : ℕ) : ℝ) + 1) / 2 + i := by
    have := (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs).le
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hF := int_P μ Kp Ts hL i l ν hν c hip hex r σn hσn Φ B hΦ Ψ0 hΨ0 s h1
  refine ⟨hF, ?_⟩
  have hT : ∀ m, Integrable (fun z : Mx i K × Mx l K => ((‖(of z.2).det‖ ^ i : ℝ) : ℂ) * LeviZetaIntegrand Φ s z.1 z.2 * (AA m z.1 * DD m z.2))
      ((muM μ i i).prod (muM μ l l)) := by
    intro m
    have dA := hL.dec i (AA m) (hAD m).1
    have dD := hL.dec l (DD m) (hAD m).2
    exact int_T μ hbl r B Φ hΦ (hex Φ hΦ.1) (AA m) (DD m) dA.1 dD.1 _
      (hσi _ h2 (AA m) dA.1.measurable dA.2.1) (hσl _ h3 (DD m) dD.1.measurable dD.2.1) s rfl
  rw [fubini_integral_parabolic_eq_sum_iterated μ hbl Φ hinv Ψ0 s hF M AA DD hblk hT]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [conv μ hbl Φ s (AA m) (DD m)]
  rfl

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
