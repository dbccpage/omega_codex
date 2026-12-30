import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.RankOneKernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SpinorDefinitions GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LevelMeanOnSpan GeneralLinearForms.Proofs₂.LocalSchurLemma GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

theorem main : AdelicAnalysis.St_bas → MirabolicExpansion.St_co1 → EisensteinSums.MirabolicCoefficientProperties → WhittakerRays.St_cut → WhittakerRays.St_expand → ClassClosedUnderSpan → St_cau → St_pi → LevelIffLocalLevel → St_one → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.AllIdeleLogNormProperties → RecurrencesAndSeparation.CoefficientTranslationLinearity → CongruenceSubgroupConjugate → LocallyConstantOfHasLevel → WhittakerFactorsAtPlace := by
  intro _ _ _ hcut _ hclsp hcau hpi _ hone hcmp _ _ _ _ _ hmod hmodv _ _ _ hcoL _ _ k _ _ _ _ v f φ M₁ hCl hM1 hSmp
  obtain ⟨hcf, -, -⟩ := id hCl
  have hφs : φ ∈ spn {v} φ := Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩
  have hOn : ∀ y : GL (Fin f.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := by
    intro y
    obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  have hco2 : ∀ (α β : ℂ) (x₁ x₂ : GL (Fin f.n) (v.adicCompletion k)) y, co 1 0 (α • (fun g => φ (g * finitePlaceEmbedding v x₁)) + β • fun g => φ (g * finitePlaceEmbedding v x₂)) y = α * co 1 0 φ (y * finitePlaceEmbedding v x₁) + β * co 1 0 φ (y * finitePlaceEmbedding v x₂) := by
    intro α β x₁ x₂ y
    rw [← actTwo, hcoL k f.n 1 0 _ φ hcf.cont, actTwo]; rfl
  have hco1' : ∀ (x₁ : GL (Fin f.n) (v.adicCompletion k)) y, co 1 0 (fun g => φ (g * finitePlaceEmbedding v x₁)) y = co 1 0 φ (y * finitePlaceEmbedding v x₁) := by
    intro x₁ y
    have := hco2 1 0 x₁ x₁ y
    simpa using this
  have hminor : ∀ (x₁ x₂ : GL (Fin f.n) (v.adicCompletion k)) (y₁ y₂ : {y : G k f.n // gv v y = 1}),
      co 1 0 φ (y₁.val * finitePlaceEmbedding v x₁) * co 1 0 φ (y₂.val * finitePlaceEmbedding v x₂) = co 1 0 φ (y₂.val * finitePlaceEmbedding v x₁) * co 1 0 φ (y₁.val * finitePlaceEmbedding v x₂) := by
    intro x₁ x₂ y₁ y₂
    by_contra hD
    set ψ₁ : G k f.n → ℂ := fun g => φ (g * finitePlaceEmbedding v x₁) with hψ₁
    set ψ₂ : G k f.n → ℂ := fun g => φ (g * finitePlaceEmbedding v x₂) with hψ₂
    have s1 : ψ₁ ∈ spn {v} φ := translate_mem_translateSpan {v} φ φ _ (hOn x₁) hφs
    have s2 : ψ₂ ∈ spn {v} φ := translate_mem_translateSpan {v} φ φ _ (hOn x₂) hφs
    have n1 : ψ₁ ≠ 0 := fun h0 => hcf.ne (funext fun g => by have := congrFun h0 (g * (finitePlaceEmbedding v x₁)⁻¹); simpa [hψ₁] using this)
    have n2 : ψ₂ ≠ 0 := fun h0 => hcf.ne (funext fun g => by have := congrFun h0 (g * (finitePlaceEmbedding v x₂)⁻¹); simpa [hψ₂] using this)
    obtain ⟨Ma, hLa⟩ := clLev (v := v) (hclsp k f φ ψ₁ {v} hCl s1 n1)
    obtain ⟨Mb, hLb⟩ := clLev (v := v) (hclsp k f φ ψ₂ {v} hCl s2 n2)
    obtain ⟨-, M₂, -, -, hM₂, hlt'⟩ := hmod k {v} Ma Mb
    have hlt : ‖pv v M₂.val‖ < 1 := hlt' v (by simp)
    obtain ⟨M₀, hMd₀, hM₀⟩ := hmodv k v (pv v M₂.val) (M₂.isUnit.map (pv v)).ne_zero hlt.le
    have L1 : Lev {v} M₀ ψ₁ := level_singleton_mono (by rw [hM₀]; exact (hM₂ v).1) hLa
    have L2 : Lev {v} M₀ ψ₂ := level_singleton_mono (by rw [hM₀]; exact (hM₂ v).2) hLb
    obtain ⟨μ, M, U, c1, c2, c3, c4, c5⟩ := hcut k f.n 1 {v} M₀ 0 (f.n - 1) one_ne_zero (Nat.zero_le _) (by have := f.pos; omega) ⟨v, by simp⟩ (by simpa only [Finset.coe_singleton] using hMd₀)
    simp only [Finset.coe_singleton] at c1 c3 c4 c5
    have hCT : IsCutOffOperatorAtPlace v f.n M₀ μ M U := ⟨c1, c2, c3, c4, fun Λ hΛ => ⟨(c5 Λ hΛ).1, fun g x h1 h2 h3 h4 => ((c5 Λ hΛ).2 g x h1 h2 h3).2 h4⟩⟩
    obtain ⟨ω, hω, hAu⟩ := hcau k f φ {v} hCl
    obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
    have hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces {v} y := fun y hy => (c2 y hy).1
    have w1 : ∃ y, gv v y = 1 ∧ co 1 0 ψ₁ y ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hD
      rw [← hco1', ← hco1' x₁ y₂.val, hh y₁.val y₁.2, hh y₂.val y₂.2]; simp
    have hℓ1 := hone k v f φ M₁ ψ₁ ψ₁ M₀ M μ U hCl hM1 hSmp s1 s1 L1 L1 hCT w1 w1
    set α := TranslatedInnerProduct (WhittakerRays.act μ ψ₂) ψ₁ 1 with hα
    set β := -TranslatedInnerProduct (WhittakerRays.act μ ψ₁) ψ₁ 1 with hβ
    have hβ0 : β ≠ 0 := neg_ne_zero.2 hℓ1
    have sψ : α • ψ₁ + β • ψ₂ ∈ spn {v} φ := Submodule.add_mem _ (Submodule.smul_mem _ _ s1) (Submodule.smul_mem _ _ s2)
    have Lψ : Lev {v} M₀ (α • ψ₁ + β • ψ₂) := fun y g hy => by
      show α • ψ₁ (g * y) + β • ψ₂ (g * y) = α • ψ₁ g + β • ψ₂ g
      rw [L1 y g hy, L2 y g hy]
    have wψ : ∃ y, gv v y = 1 ∧ co 1 0 (α • ψ₁ + β • ψ₂) y ≠ 0 := by
      by_contra hh
      push Not at hh
      have e1 := hh y₁.val y₁.2
      have e2 := hh y₂.val y₂.2
      rw [hco2] at e1 e2
      apply hD
      apply mul_left_cancel₀ hβ0
      linear_combination (co 1 0 φ (y₁.val * finitePlaceEmbedding v x₁)) * e2 - (co 1 0 φ (y₂.val * finitePlaceEmbedding v x₁)) * e1
    have hne := hone k v f φ M₁ _ ψ₁ M₀ M μ U hCl hM1 hSmp sψ s1 Lψ L1 hCT wψ w1
    apply hne
    rw [actLin, p1 _ _ _ (Submodule.smul_mem _ _ (act_mem_translateSpan {v} φ ψ₁ s1 μ hμ)) (Submodule.smul_mem _ _ (act_mem_translateSpan {v} φ ψ₂ s2 μ hμ)) s1, p2 _ _ _ (act_mem_translateSpan {v} φ ψ₁ s1 μ hμ) s1, p2 _ _ _ (act_mem_translateSpan {v} φ ψ₂ s2 μ hμ) s1, hα, hβ]
    ring
  obtain ⟨w, κ₀, hA⟩ := exists_product_of_minors_eq_zero (fun (x : GL (Fin f.n) (v.adicCompletion k)) (y : {y : G k f.n // gv v y = 1}) => co 1 0 φ (y.val * finitePlaceEmbedding v x)) (fun x₁ x₂ y₁ y₂ => hminor x₁ x₂ y₁ y₂)
  have hj : ∀ x : GL (Fin f.n) (v.adicCompletion k), gv v (finitePlaceEmbedding v x) = x := fun x => ((hcmp k f.n).jF v x).2.1
  have h1 : ∀ h : G k f.n, gv v (h * finitePlaceEmbedding v (gv v h)⁻¹) = 1 := fun h => by rw [map_mul, hj, mul_inv_cancel]
  refine ⟨w, fun h => κ₀ ⟨h * finitePlaceEmbedding v (gv v h)⁻¹, h1 h⟩, fun h => ?_, fun x h => ?_⟩
  · have := hA (gv v h) ⟨_, h1 h⟩
    simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this
  · show κ₀ _ = κ₀ _
    congr 1
    apply Subtype.ext
    show h * finitePlaceEmbedding v x * finitePlaceEmbedding v (gv v (h * finitePlaceEmbedding v x))⁻¹ = h * finitePlaceEmbedding v (gv v h)⁻¹
    rw [map_mul, hj, _root_.mul_inv_rev, map_mul, mul_assoc, ← mul_assoc (finitePlaceEmbedding v x), ← map_mul, mul_inv_cancel, map_one, one_mul]

end GeneralLinearForms.Proofs₂.MultiplicityOneKernelFactorization
