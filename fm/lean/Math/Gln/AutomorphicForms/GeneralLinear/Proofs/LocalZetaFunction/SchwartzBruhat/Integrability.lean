import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CharacterLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzBruhatIntegrability
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix GeneralLinearForms.GodementJacquet GeneralLinearForms.SpinorDefinitions

theorem core (hln : AdelicAnalysis.AllIdeleLogNormProperties) (hsbM : SchwartzBruhatProductMajorant) (hsbC : SchwartzBruhatProductContinuous) (hintg : AuxiliaryIntegralProperty) {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (n : ℕ) (P : Finset (Pl k)) (Ψ : ∀ u : Pl k, Mx n (u.adicCompletion k) → ℂ)
    (b : (Fin (n * n) → EE k) → ℂ) (c : (Ad k)ˣ) (F : G k n → ℂ) (w : ℂ) (hΨ : ∀ u ∈ P, Ψ u ∈ TsF (u.adicCompletion k) n) (hb : Continuous b) (hb' : ∀ N : ℕ, ∃ C, ∀ u, ‖b u‖ * (1 + ‖u‖) ^ N ≤ C)
    (hc : pinf c.val = 1) (hF : Bc F) (hw : (n : ℝ) * n + 1 < w.re) (τ : Fin (n * n) ≃ Fin (n * n)) :
    Integrable (fun y : G k n => AdelicProductTestFunction P Ψ b (fun i => c.val * MatrixZetaIntegrals.vec y.val (τ i)) * F y * exp (w * lnd y)) Measure.haar := by
  obtain ⟨P₀, hP₀⟩ := hintg k n w.re hw
  obtain ⟨C, c', hC⟩ := hsbM k n P Ψ b hΨ hb' P₀
  obtain ⟨hFc, CF, hCF⟩ := hF
  have hCF0 : 0 ≤ CF := le_trans (norm_nonneg _) (hCF 1)
  have cv : Continuous fun y : G k n => (y.val : Matrix (Fin n) (Fin n) (Ad k)) := Units.continuous_val
  have cvec : ∀ i : Fin (n * n), Continuous fun y : G k n => MatrixZetaIntegrals.vec y.val i := fun i => cv.matrix_elem _ _
  have hSBc : Continuous fun y : G k n => AdelicProductTestFunction P Ψ b (fun i => c.val * MatrixZetaIntegrals.vec y.val (τ i)) :=
    (hsbC k n P Ψ b (fun u hu => (hΨ u hu).1) hb).comp (continuous_pi fun i => continuous_const.mul (cvec (τ i)))
  have hlnd : Continuous fun y : G k n => lnd y := (hln k).cont.comp GeneralLinearGroup.continuous_det
  have gze : ∀ x : Ad k, gz P₀ c' (c.val * x) = gz P₀ (c' * c) x := fun x => by
    unfold gz
    rw [map_mul, hc, one_mul, Units.val_mul, mul_assoc]
  have h1 := hP₀ (C * CF) (c' * c) (fun y => AdelicProductTestFunction P Ψ b (fun i => c.val * MatrixZetaIntegrals.vec y.val (τ i)) * F y) (hSBc.mul hFc).measurable (fun y => by
    rw [norm_mul]
    have a1 := hC fun i => c.val * MatrixZetaIntegrals.vec y.val (τ i)
    simp only [gze] at a1
    rw [Equiv.prod_comp τ fun i => gz P₀ (c' * c) (MatrixZetaIntegrals.vec y.val i)] at a1
    have g0 : 0 ≤ C * ∏ i, gz P₀ (c' * c) (MatrixZetaIntegrals.vec y.val i) := le_trans (norm_nonneg _) a1
    calc ‖AdelicProductTestFunction P Ψ b fun i => c.val * MatrixZetaIntegrals.vec y.val (τ i)‖ * ‖F y‖ ≤ (C * ∏ i, gz P₀ (c' * c) (MatrixZetaIntegrals.vec y.val i)) * CF := mul_le_mul a1 (hCF y) (norm_nonneg _) g0
      _ = _ := by ring)
  refine h1.mono ((hSBc.mul hFc).mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlnd)))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul _ (exp _), Complex.norm_exp, Complex.norm_exp]
  simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → SchwartzBruhatProductMajorant → SchwartzBruhatProductContinuous → AuxiliaryIntegralProperty → SchwartzBruhatProductIntegrable := by
  intro _ _ hln hsbM hsbC hintg k _ _ _ n P Ψ b c F w hΨ hb hb' hc hF hw
  refine ⟨by simpa using core hln hsbM hsbC hintg n P Ψ b c F w hΨ hb hb' hc hF hw (Equiv.refl _), ?_⟩
  have := core hln hsbM hsbC hintg n P Ψ b c F w hΨ hb hb' hc hF hw ((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv)
  have e : ∀ (y : G k n) (i : Fin (n * n)), MatrixZetaIntegrals.vec y.val (((finProdFinEquiv.symm.trans (Equiv.prodComm _ _)).trans finProdFinEquiv) i) = MatrixZetaIntegrals.vec y.valᵀ i := fun y i => by
    have h0 : ∀ (x : Matrix (Fin n) (Fin n) (Ad k)) (l : Fin (n * n)), MatrixZetaIntegrals.vec x l = x (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 := fun _ _ => rfl
    rw [h0, h0]
    simp
  simp only [e] at this
  exact this

end GeneralLinearForms.Proofs₂.SchwartzBruhatIntegrability
