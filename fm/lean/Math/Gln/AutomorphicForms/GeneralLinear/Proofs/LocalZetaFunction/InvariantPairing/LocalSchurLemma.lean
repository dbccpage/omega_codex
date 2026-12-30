import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.Irreducibility

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSchurLemma
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem level_singleton_mono {v : Pl k} {M M' : (Ad k)ˣ} (h : ‖pv v M'.val‖ ≤ ‖pv v M.val‖) {φ : G k n → ℂ} (hφ : Lev {v} M φ) : Lev {v} M' φ := by
  intro y g hy
  refine hφ y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ?_⟩⟩
  by_cases hu : u = v
  · subst hu; exact ((hy.2.2 u).2 a b).trans h
  · rw [hy.2.1 u (by simpa using hu)]; simp

theorem clLev {v : Pl k} {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : ∃ M₁ : (Ad k)ˣ, Lev {v} M₁ φ := by
  obtain ⟨-, -, M₁, -, hLev₁⟩ := h
  exact ⟨M₁, fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩⟩

theorem main : AdelicAnalysis.St_bas → ClassClosedUnderSpan → St_irr → St_schur → LevelIffLocalLevel → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → MirabolicExpansion.St_co1 → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → St_cau → St_pi → SchurOnSpan := by
  intro _ hclsp hirr hschur _ _ _ _ _ _ _ hmod _ _ _ _ _ _ _ _ hcau hpi k _ _ _ _ v f φ M hCl hM1 hSmp a ha b hb y hy
  by_cases ha0 : a = 0
  · subst ha0; simp [TranslatedInnerProduct, per]
  by_cases hb0 : b = 0
  · subst hb0; simp [TranslatedInnerProduct, per]
  have hCla := hclsp k f φ a {v} hCl ha ha0
  have hClb := hclsp k f φ b {v} hCl hb hb0
  obtain ⟨Ma, hLa⟩ := clLev (v := v) hCla
  obtain ⟨Mb, hLb⟩ := clLev (v := v) hClb
  obtain ⟨-, M₂, -, -, hM₂, -⟩ := hmod k {v} Ma Mb
  obtain ⟨-, M', -, -, hM', hlt'⟩ := hmod k {v} M₂ M
  have hlt : ‖pv v M'.val‖ < 1 := hlt' v (by simp)
  have hφa : φ ∈ spn {v} a := hirr k v f φ M hCl hM1 hSmp a ha ha0
  have hle : spn {v} φ ≤ spn {v} a := translateSpan_le_of_mem {v} a φ hφa
  have hle' : spn {v} a ≤ spn {v} φ := translateSpan_le_of_mem {v} φ a ha
  have La : Lev {v} M' a := level_singleton_mono ((hM' v).1.trans (hM₂ v).1) hLa
  have Lb : Lev {v} M' b := level_singleton_mono ((hM' v).1.trans (hM₂ v).2) hLb
  have Lφ : Lev {v} M' φ := level_singleton_mono (hM' v).2 hSmp.1
  have hSmp' : IsSimpleVector v M' a := ⟨La, fun ψ' hψ' h0 => translateSpan_le_of_mem {v} ψ' φ (hirr k v f φ M hCl hM1 hSmp ψ' (hle' hψ'.1) h0) ha⟩
  have has : a ∈ spn {v} a := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hyA : y ∈ CongruenceSetAt v f.n (pv v M'.val) := by
    show gv v y ∈ PrincipalCongruenceSubgroup₉ v f.n (pv v M'.val)
    rw [hy]; exact ⟨(KO v f.n).one_mem, fun i j => by simp⟩
  have e1 := hschur k v f a M' hCla hlt.le hSmp' a ⟨has, La⟩ b ⟨hle hb, Lb⟩ y hyA
  have e2 := hschur k v f a M' hCla hlt.le hSmp' φ ⟨hφa, Lφ⟩ φ ⟨hφa, Lφ⟩ y hyA
  obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
  have hN : TranslatedInnerProduct a a 1 ≠ 0 := fun h => ha0 ((hpi k f.n ω a a a f.pos hω (hAu a ha) (hAu a ha) (hAu a ha)).2.2.2.2.1 h)
  apply mul_right_cancel₀ hN
  linear_combination (TranslatedInnerProduct φ φ 1) * e1 - (TranslatedInnerProduct a b 1) * e2

end GeneralLinearForms.Proofs₂.LocalSchurLemma
