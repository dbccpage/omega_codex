import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.RationalIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k]

theorem level_of_mem_span_translates_of_ne (hcmp : AdelicAnalysis.St_cmp) {n : ℕ} (v u : Pl k) (huv : u ≠ v) (M : (Ad k)ˣ) (φ₁ φ : G k n → ℂ) (h₁ : Lev {u} M φ₁) (hφ : φ ∈ spn {v} φ₁) : Lev {u} M φ := by
  refine Submodule.span_induction (p := fun ψ _ => Lev {u} M ψ) ?_ ?_ ?_ ?_ hφ
  · rintro ψ ⟨y, hy, rfl⟩ y' g hy'
    have hc : y' * y = y * y' := by
      apply (hcmp k n).ext
      · rw [map_mul, map_mul, hy.1]
        have : glInfiniteComponent y' = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy'.1))
        rw [this]
      · intro w
        rw [map_mul, map_mul]
        by_cases hw : w = u
        · subst hw
          have : gv w y = 1 := hy.2 w (by simpa using huv)
          rw [this]; simp
        · have : gv w y' = 1 := hy'.2.1 w (by simpa using hw)
          rw [this]; simp
    show φ₁ (g * y' * y) = φ₁ (g * y)
    rw [mul_assoc, hc, ← mul_assoc]
    exact h₁ y' (g * y) hy'
  · intro y g _; rfl
  · intro a b _ _ ha hb y g hy
    show a (g * y) + b (g * y) = a g + b g
    rw [ha y g hy, hb y g hy]
  · intro c a _ ha y g hy
    show c • a (g * y) = c • a g
    rw [ha y g hy]

theorem main : AdelicAnalysis.St_bas → NumberFieldPlaces.St_q1 → St_chr → EigenformClassNonempty → ClassClosedUnderSpan → SimpleVectorExists → St_ball → TruncatedZetaOperatorStability → LevelIffLocalLevel → LocalTransformsPreserveTestFunctions → St_cau → St_pi → GlobalFunctionalEquationSimpleVector → ZerosPolesFromFunctionalEquations → AdelicAnalysis.St_cmp → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable →
    St_mod → ModulusWithGivenComponent → CongruenceIndicatorIsTestFunction → St_shift → TranslatesPreserveClass → LocalFunctionalEquationEigenform := by
  intro _ hq1 hchr hclne hclsp hsmp hball hstR hlevj hloc2 hcau hpi hgjA hana hcmp _ _ _ _ hmod _ hik hshift hemS k _ _ _ _ v μ _ f c M₀ hf hG
  obtain ⟨φ₁, hφ₁⟩ := hclne k f hf
  obtain ⟨hcf₁, -, M₁, -, hLev₁⟩ := id hφ₁
  obtain ⟨S₀, M, -, hMd, hle, hlt⟩ := hmod k {v} M₁ M₀
  have hltv : ‖pv v M.val‖ < 1 := hlt v (by simp)
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have hLevM : Lev Set.univ M φ₁ := fun y g hy => hLev₁ y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hle u).1⟩⟩
  have hLu : ∀ u, Lev {u} M φ₁ := fun u y g hy => hLevM y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ, hφE, hφ0, hSmp⟩ := hsmp k v f φ₁ M hφ₁ (hLu v)
  have hClφ : InCuspidalClass f φ := hclsp k f φ₁ φ {v} hφ₁ hφE.1 hφ0
  have hLevφ : Lev Set.univ M φ := by
    obtain ⟨hcf, -, -⟩ := id hClφ
    refine (hcmp k f.n).lev Set.univ M φ hcf.cont fun u _ => ?_
    by_cases hu : u = v
    · subst hu; exact hφE.2
    · exact level_of_mem_span_translates_of_ne hcmp v u hu M φ₁ φ (hLu u) hφE.1
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨hIKT, hIKB, V, hV, hIo⟩ := hik k v f.n μ (pv v M.val) ht0 hltv
  obtain ⟨-, c₁, c₂, hc₁, hc₂, hF0, hF1⟩ := hloc2 k v f.n μ (pv v M.val) ρ hρ ht0 hltv
  have K : ∀ ψ ∈ LevelPartOfTranslateSpan v M φ, ψ ≠ 0 → ∀ Pg Qg, Rep v f.n c Pg Qg → _ := fun ψ hψ hψ0 Pg Qg hRg =>
    core hq1 hball hstR hlevj hcau hpi hgjA hana hshift v μ f c ψ S₀ M ρ V c₁ c₂ hρ (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).1 hMd (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).2.1 hltv
      (hemS k v f φ ψ M hClφ hLevφ hSmp hψ hψ0).2.2.1 hG hIKT hIKB hV (fun e g => hIo (G k f.n) (finitePlaceEmbedding v) ψ ((hlevj k v f.n M ψ).1 hψ.2) e g) hc₁ hc₂ hF0 hF1 Pg Qg hRg
  have hφs : φ ∈ LevelPartOfTranslateSpan v M φ := ⟨Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩, hSmp.1⟩
  have hq : 1 < q v := by have := (hq1 k).1 v; linarith
  refine ⟨?_, M, φ, fun u => (hle u).2, hltv, ht0, hClφ, hSmp, ((c₂ * V : ℝ) : ℂ), by exact_mod_cast (mul_pos hc₂ hV).ne', ?_⟩
  · intro hc0
    have hR0 : Rep v f.n c 0 1 := ⟨one_ne_zero, 0, fun s _ => by simp [hc0, hasSum_zero]⟩
    exact (K φ hφs hφ0 0 1 hR0).1 rfl
  · intro ψ hψ Ψ hΨ hΨB P Q P' Q' Pg Qg hR hR' hRg X hX
    by_cases hψ0 : ψ = 0
    · subst hψ0
      have z : ∀ Ψ' : Mx f.n (v.adicCompletion k) → ℂ, tc v μ Ψ' (0 : G k f.n → ℂ) = fun _ => 0 := by
        intro Ψ'; funext e; simp [tc, TranslatedInnerProduct, per]
      rw [z] at hR hR'
      rw [numerator_eq_zero_of_rationalRepresentation_zero hq hR, numerator_eq_zero_of_rationalRepresentation_zero hq hR']; simp
    · exact (K ψ hψ hψ0 Pg Qg hRg).2 Ψ hΨ hΨB P Q P' Q' hR hR' X hX

end GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore
