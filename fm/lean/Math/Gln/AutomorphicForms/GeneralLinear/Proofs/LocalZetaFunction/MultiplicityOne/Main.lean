import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.RankOneKernel
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.PoleComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalMultiplicityOne₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization GeneralLinearForms.Proofs₂.ClassPoleComparison

theorem main : RankinSelbergIntegrals.St_self → ForcedZeros.St_rs1 → ClassClosedUnderSpan → SchurOnSpan → WhittakerProportionalOffPlace → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → St_cau → St_pi → St_one := by
  intro hself hrs hclsp hschV honD _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcoL _ _ hcau hpi k _ _ _ _ v f φ M₁ ψ ψ' M₀ M μ U hCl hM1 hSmp hψ hψ' hL hL' hCT hw hw' h0
  have hco0 : ∀ y, co 1 0 (0 : G k f.n → ℂ) y = 0 := by
    intro y
    have := congrFun (hcoL k f.n 1 0 0 (0 : G k f.n → ℂ) continuous_zero) y
    have z : ∀ Θ : G k f.n → ℂ, WhittakerRays.act (0 : G k f.n →₀ ℂ) Θ = 0 := fun Θ => by funext g; simp [WhittakerRays.act]
    rw [z, z] at this
    exact this
  have n1 : ψ ≠ 0 := by
    rintro rfl; obtain ⟨y, -, hy⟩ := hw; exact hy (hco0 y)
  have n2 : ψ' ≠ 0 := by
    rintro rfl; obtain ⟨y, -, hy⟩ := hw'; exact hy (hco0 y)
  have hClψ := hclsp k f φ ψ {v} hCl hψ n1
  have hClψ' := hclsp k f φ ψ' {v} hCl hψ' n2
  obtain ⟨hcf, -, -⟩ := id hCl
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hN : TranslatedInnerProduct φ φ 1 ≠ 0 := fun h => hcf.ne ((hpi k f.n ω φ φ φ f.pos hω (hAu φ hφs) (hAu φ hφs) (hAu φ hφs)).2.2.2.2.1 h)
  have ha : WhittakerRays.act μ ψ ∈ spn {v} φ := act_mem_translateSpan {v} φ ψ hψ μ fun y hy => (hCT.2.1 y hy).1
  have horth : ∀ x, gv v x = 1 → TranslatedInnerProduct (WhittakerRays.act μ ψ) ψ' x = 0 := by
    intro x hx
    have := hschV k v f φ M₁ hCl hM1 hSmp _ ha ψ' hψ' x hx
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hN
  obtain ⟨d, η', φ', C₀, ok, ok2, fc, rl, cusp, orth⟩ := honD k v f ψ ψ' M₀ M μ U hClψ hClψ' hL hL' hCT hw hw' horth
  obtain ⟨u, σ₀, hσ, hR⟩ := hrs k f.n d η' (cj d.A) φ' C₀ _ ok ok2 fc rl
  obtain ⟨B', H, hHd, -, hprod, hP⟩ := hR (σ₀ + 3) (by linarith)
  obtain ⟨-, H₁, hH₁d, hH₁1, hprod₁⟩ := hself k d.PlacesWithChosenPlace d.A cusp
  let g : {w // w ∉ d.PlacesWithChosenPlace} → {w // w ∉ d.S} := fun w => ⟨w.1, fun h => w.2 (Finset.mem_insert_of_mem h)⟩
  have hg : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x : {w // w ∉ d.S} => x.1) h)
  obtain ⟨u0, h1⟩ := cmp H H₁ u σ₀ (σ₀ + 3) hσ (by linarith) hHd hH₁d hH₁1 fun s hs hn => by
    have p1 := hprod s hs hn
    rw [← hg.hasProd_iff] at p1
    · refine HasProd.unique ?_ (hprod₁ s (by linarith))
      convert p1 using 1
      funext w
      have hne : w.1 ≠ d.v := fun h => w.2 (h ▸ Finset.mem_insert_self _ _)
      simp only [Function.comp, g, Function.update_of_ne hne]
    · intro x hx
      have hxv : x.1 = d.v := by
        by_contra hne
        exact hx ⟨⟨x.1, fun h => (Finset.mem_insert.1 h).elim hne x.2⟩, rfl⟩
      rw [hxv, Function.update_self]; simp
  subst u0
  have e : (1 : ℂ) + ((0 : ℝ) : ℂ) * I = 1 := by simp
  rw [e] at hP
  obtain ⟨w, hw₁, y, hyS, hy⟩ := hP (by rw [norm_one]; linarith) h1
  exact hy (orth w hw₁ y hyS)

end GeneralLinearForms.Proofs₂.LocalMultiplicityOne₂
