import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.GaussSums.ShellExistence
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.TateIntegrals.ShellSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussSumSingleShell₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TateDiagonalIntegral

theorem main : GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.St_chr → LocalZetaFunction.RamifiedGaussSumTransform → AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → GaussSumSingleShell := by
  intro hlc hchr _ hbas _ k _ _ v μ _ ϖ t ξ hL hξ
  have B := hbas k
  obtain ⟨hprop, -, hμ⟩ := hlc k v
  obtain ⟨ρ, hρ⟩ := hchr k v
  have := hprop
  have : IsUltrametricDist (v.adicCompletion k) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ((B.nrm v x).2.2 y).2
  have hp : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := ((B.nrm v ϖ.val).2.1 1).1 hL.1
  have hp1 : ‖ϖ.val‖ < 1 := by
    by_contra hc
    have h1 := ((B.nrm v (1 : v.adicCompletion k)).2.2 ϖ.val).1.1 (by rw [norm_one]; exact not_lt.1 hc)
    rw [hL.1, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega
  have hpe : ∀ e : ℤ, ‖ϖ.val‖ ^ e = q v ^ (-e) := fun e => by rw [hp, ← zpow_mul]; congr 1; ring
  have D : Dat μ (fun x : v.adicCompletion k => psi (ev v x)) ρ ξ.1 ϖ t :=
    { sc := fun a ha => (hμ μ inferInstance).2.1 a ha
      pos := hρ.pos, add := hρ.add, one := hρ.one, non := hρ.non
      t0 := hL.2.1, t1 := hL.2.2, xt := ξ.2.2, p1 := hp1, xp := ξ.2.1
      val := fun x hx => by
        by_contra hc
        refine hx (sh_union v x fun h => ?_)
        obtain ⟨e, he⟩ := mem_iUnion.1 h
        exact hc ⟨e, by rw [hpe]; exact (sh_norm B).1 he⟩
      ne := fun h => hξ (Subtype.ext h) }
  obtain ⟨d, γ, hγ, h⟩ := pure D
  refine ⟨d, γ, hγ, fun e => ?_⟩
  rw [← h e, ← integral_indicator (show MeasurableSet {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} from sh_meas B v e)]
  congr 1; funext x
  by_cases hx : x ∈ ValuationShell v e
  · rw [indicator_of_mem (show x ∈ {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} from hx), gI, if_pos (by rw [hpe]; exact (sh_norm B).1 hx)]; rfl
  · rw [indicator_of_notMem (show x ∉ {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} from hx), gI, if_neg (fun h => hx ((sh_norm B).2 (by rw [← hpe]; exact h)))]

end GeneralLinearForms.Proofs₂.GaussSumSingleShell₂
