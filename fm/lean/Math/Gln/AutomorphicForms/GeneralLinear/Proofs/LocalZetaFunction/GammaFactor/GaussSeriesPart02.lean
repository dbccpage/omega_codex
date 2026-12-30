import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.EigenRelationSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.LocalZetaLinearCombination

theorem main : AdelicAnalysis.St_bas → WhittakerRays.LevelAnnihilatorDependsOnClass → St_chr → St_ball → TruncatedZetaOperatorStability → St_conj → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → St_ser → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → ClassClosedUnderSpan → LocalZetaFunction.EigenvaluesScalarOnClass := by
  intro _ hadm2 hchr hball hstR hconj hfsum hiolev hlevj hser hcmp _ _ _ _ _ hmod _ hclsp k _ _ _ _ v μ _ f ψ c hClψ hev
  obtain ⟨ρ, hρ⟩ := hchr k v
  have hPr := eigenrelation_of_mem_span hchr hball hconj hfsum hlevj hcmp hclsp v μ f ψ c hClψ hev
  have hTs : ∀ R : ℝ, 0 < R → TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := fun R hR => by
    rw [ballChar_eq_indicatorChar]; exact (hball k v f.n _ ρ 1 R hρ (by simp) hR).1
  obtain ⟨hcf, -, -⟩ := id hClψ
  obtain ⟨Cb, hCb⟩ := hcf.bdd
  obtain ⟨tψ, htψ, hLjψ⟩ := exists_level_of_class (v := v) hlevj hClψ
  obtain ⟨g₀, hg₀⟩ : ∃ g, ψ g ≠ 0 := by
    by_contra h; push Not at h; exact hcf.ne (funext h)
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, hR0⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
    obtain ⟨e₀, he₀⟩ := (hser k v f.n μ (G k f.n) (finitePlaceEmbedding v) ψ tψ Cb htψ hLjψ hCb _ (hTs R hR0)).1
    refine ⟨e₀, fun e he => ?_⟩
    have := hR e g₀
    rw [he₀ e he, io0] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hg₀
  intro φ hCl
  obtain ⟨hcfφ, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨Cφ, hCφ⟩ := hcfφ.bdd
  obtain ⟨-, M, -, -, hM, hlt'⟩ := hmod k {v} M₁ M₁
  have hlt : ‖pv v M.val‖ < 1 := hlt' v (by simp)
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have htn : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ht0
  have hLvφ : Lev {v} M φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hM u).1⟩⟩
  set R₁ := ρ / ‖pv v M.val‖ with hR₁
  have hR₁p : 0 < R₁ := div_pos hρ.pos htn
  have htR : ‖pv v M.val‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have hb := hball k v f.n _ ρ (pv v M.val) R₁ hρ hlt.le hR₁p
  have key : ∀ e : ℤ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) φ = c e • φ := by
    intro e
    obtain ⟨m, -, hm⟩ := hfsum k v f.n μ (pv v M.val) e ht0 _ (hTs R₁ hR₁p)
    have hact : ∀ F : G k f.n → ℂ, Lev {v} M F → WhittakerRays.act (m.mapDomain (finitePlaceEmbedding v) + Finsupp.single 1 (-c e)) F = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) F - c e • F := by
      intro F hF
      funext g
      rw [act_eq_linearCombination, map_add, ← act_eq_linearCombination, act_mapDomain_eq_linearCombination, Finsupp.linearCombination_single, Finsupp.linearCombination_apply, Pi.sub_apply, hm (G k f.n) (finitePlaceEmbedding v) F ((hlevj k v f.n M F).1 hF) g]
      simp only [mul_one, Pi.smul_apply, smul_eq_mul, neg_mul]
      rw [sub_eq_add_neg]
    have hlevT : ∀ F : G k f.n → ℂ, Lev {v} M (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) F) := by
      intro F
      refine (hlevj k v f.n M _).2 (hiolev k v f.n μ (pv v M.val) (G k f.n) (finitePlaceEmbedding v) F _ hlt.le ?_)
      intro κ hκ z
      unfold restrictToDetValuation
      have hd : Valued.v (of (of.symm (κ.val * of z))).det = Valued.v (of z).det := by
        rw [Equiv.apply_symm_apply, Matrix.det_mul, map_mul, valued_det_of_mem_maximalCompact hκ.1, one_mul]
      rw [hd, ballChar_eq_indicatorChar, (hb.2.2 htR.le κ hκ z).1]
    have := hadm2 k v f ψ φ M (m.mapDomain (finitePlaceEmbedding v) + Finsupp.single 1 (-c e)) hClψ hCl (by
        intro y hy
        rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
        · obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
          obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y'
          exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
        · have : y = 1 := by simpa using Finsupp.support_single_subset h
          subst this
          exact ⟨by simp, fun u _ => by simp⟩)
      (fun F hF => by
        rw [hact F hF]
        intro y g hy
        show _ - c e • F (g * y) = _ - c e • F g
        rw [hlevT F y g hy, hF y g hy])
      (fun φ' hφ' hL' => by
        rw [hact φ' hL']
        obtain ⟨-, ⟨C', hC'⟩, hev'⟩ := hPr φ' hφ'
        obtain ⟨R, hR, hRge⟩ := (hev'.and (eventually_ge_atTop R₁)).exists
        funext g
        have h1 := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ' _ ρ (pv v M.val) C' R₁ R hρ ht0 hlt ((hlevj k v f.n M φ').1 hL') hC' htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
        show LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) φ' g - c e • φ' g = 0
        rw [ballChar_eq_indicatorChar, h1, ← ballChar_eq_indicatorChar, hR e g]; simp) hLvφ
    rw [hact φ hLvφ] at this
    exact sub_eq_zero.1 this
  filter_upwards [eventually_ge_atTop R₁] with R hRge e g
  have h1 := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) φ _ ρ (pv v M.val) Cφ R₁ R hρ ht0 hlt ((hlevj k v f.n M φ).1 hLvφ) hCφ htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hRge htn.le) e g
  rw [ballChar_eq_indicatorChar, ← h1, ← ballChar_eq_indicatorChar, key e]; rfl

end GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation
