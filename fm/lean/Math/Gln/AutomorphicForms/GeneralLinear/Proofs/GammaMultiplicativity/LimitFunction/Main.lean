import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.Relations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaLimitFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem main : LocalZetaFunction.St_ball → TranslatesPreserveLocalWhittaker → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → ReductionTheory.St_mat → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.TruncatedOperatorFiniteSum → St_p2 := by
  intro hball hactl hlc hchr hb hc _ _ hm hlevj hfs
  intro k _ _ _ _ v μ _ ϖ f φ c₀ i l h α F c P ρ hϖ hCl hPe hρ hE hnE
  obtain ⟨ρ₀, hch⟩ := hchr k v
  obtain ⟨-, -, M, -, hLev⟩ := hCl
  have hLj : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) φ := (hlevj k v f.n M φ).1 fun y g hy =>
    hLev y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩
  have ht : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hMid : Mid F := mid_of_rel hactl hPe.rel ht hLj
  obtain ⟨F', hL⟩ := exF (fun g => auxiliaryTransform P (ak v μ ϖ i F g)) ρ hρ fun g => by
    obtain ⟨k₀, h0⟩ := hE g
    exact ⟨k₀, fun j hj => by rw [← shf_mul_X_sub_C]; exact h0 j hj⟩
  have hL' : IsEventualValue P ρ (ak v μ ϖ i F) F' := hL
  have hrel' : Rel φ F' := relations_of_limitFunction hlc hc hm μ hMid hPe.rel ϖ i hρ hL'
  refine ⟨F', ?_, fun y g hy => tr2 hρ hL' g (y * g) _ (unitMean_unipotent_mul_eventually hb μ F hϖ i hch hPe.ty y g hy),
    fun t g ht' => limitFunction_torus_equivariant hb hlc hm μ F hϖ i (by omega) α hPe.len hρ hL' hPe.tor t g ht', hrel',
    limitFunction_shellIntegral_eigen hball hfs hlc hb hc hm μ hMid ϖ i l h hρ (mid_of_rel hactl hrel' ht hLj) hL' hch c hPe.ser⟩
  by_contra hne
  push Not at hne
  refine hnE fun g => ?_
  obtain ⟨k₀, h0⟩ := hL g
  exact ⟨k₀, fun j hj => by rw [h0 j hj, hne g, mul_zero]⟩

end GeneralLinearForms.Proofs₂.GammaLimitFunction
