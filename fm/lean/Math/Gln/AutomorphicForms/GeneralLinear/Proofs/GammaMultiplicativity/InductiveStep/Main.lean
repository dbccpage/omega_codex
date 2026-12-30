import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.SeriesRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem main : AdelicAnalysis.St_cmp → LocalZetaFunction.St_ball → LocalZetaFunction.St_ser → AdelicAnalysis.St_bas → ReductionTheory.St_mat → LocalZetaFunction.St_chr → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → LocalZetaFunction.TruncatedZetaOperatorStability → LocalZetaFunction.St_conj → St_p2 → St_row → St_p3 := by
  intro hcm hball hser hb hm hchr hlevj hf hst hcj hp2 hrow k _ _ _ _ v μ _ ϖ f φ c₀ i l h h' α F c P ρ hϖ hCl hPe hρ hE hnE
  obtain ⟨F', ne, ty, tor, rel, ser⟩ := hp2 k v μ ϖ f φ c₀ i l h α F c P ρ hϖ hCl hPe hρ hE hnE
  obtain ⟨ρ', hχ⟩ := hchr k v
  obtain ⟨_, _, M, -, hL⟩ := hCl
  have hL' : Lev {v} M φ := fun y g hy => hL y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  have hF : HasLevelAlong v (MonoidHom.id _) (pv v M.val) F' := lev_F rel ((hlevj k v f.n M φ).1 hL')
  have t00 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have z0 : ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) ≠ 0 := mul_ne_zero hρ (residueCard_rpow_ne_zero v _)
  have hz : (α ++ [ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ)]).getD i 1 = ρ * ((q v ^ (((f.n : ℝ) - 1) / 2 - i) : ℝ) : ℂ) := by
    rw [List.getD_append_right _ _ _ _ (by rw [hPe.len]), hPe.len]; simp
  obtain ⟨c', bd, ⟨C2, a2, C20, g2⟩, ser'⟩ := core hb hcm hm hf hst hcj hball hser hrow μ hχ hϖ h h' hz z0 ty tor t00 hF c ser ne
  obtain ⟨C1, a1, C10, g1⟩ := hPe.gen
  refine ⟨F', c', ⟨by simp [hPe.len], ?_, ne, ty, tor, rel, ser', bd, C1 * C2, a1 + a2, mul_ne_zero C10 C20, ?_⟩⟩
  · intro h0
    rcases List.mem_append.1 h0 with h1 | h1
    · exact hPe.nz h1
    · exact z0 (List.mem_singleton.1 h1).symm
  · rw [g1, g2, List.map_append, List.prod_append, ← HahnSeries.single_mul_single]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring

end GeneralLinearForms.Proofs₂.GammaInductiveStep
