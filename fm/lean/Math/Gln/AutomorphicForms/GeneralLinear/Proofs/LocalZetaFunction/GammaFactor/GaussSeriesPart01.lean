import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.GammaFactor.LinearityOnSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGammaSpanSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.PoleOrderIdentity GeneralLinearForms.Proofs₂.LocalGammaSpanEigenrelation

theorem main : AdelicAnalysis.St_bas → WhittakerRays.LevelVectorsFiniteDimensional → St_chr → St_ball → TruncatedZetaOperatorStability → St_conj → TruncatedOperatorFiniteSum → IntegralOperatorLevel → LevelIffLocalLevel → CommutingJointEigenvector → ClassClosedUnderSpan → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → St_ser → LocalZetaFunction.St_gs1 := by
  intro _ hadm1 hchr hball hstR hconj hfsum hiolev hlevj hjev hclsp hcmp _ _ _ _ _ hmod _ _ k _ _ _ _ v μ _ f φ hCl
  obtain ⟨ρ, hρ⟩ := hchr k v
  obtain ⟨hcf, -, M₁, -, hLev₁⟩ := id hCl
  obtain ⟨-, M, -, -, hM, hlt'⟩ := hmod k {v} M₁ M₁
  have hlt : ‖pv v M.val‖ < 1 := hlt' v (by simp)
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  have htn : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ht0
  have hLvφ : Lev {v} M φ := fun y g hy => hLev₁ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hM u).1⟩⟩
  set R₁ := ρ / ‖pv v M.val‖ with hR₁
  have hR₁p : 0 < R₁ := div_pos hρ.pos htn
  have htR : ‖pv v M.val‖ * R₁ = ρ := by rw [hR₁]; field_simp
  have hb := hball k v f.n _ ρ (pv v M.val) R₁ hρ hlt.le hR₁p
  have hTs : ∀ R : ℝ, 0 < R → TruncatedTraceCharacter₂ v f.n R ∈ TsF (v.adicCompletion k) f.n := fun R hR => by
    rw [ballChar_eq_indicatorChar]; exact (hball k v f.n _ ρ 1 R hρ (by simp) hR).1
  let W : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := LevelPartOfTranslateSpan v M φ
      add_mem' := fun {a b} ha hb => ⟨(spn {v} φ).add_mem ha.1 hb.1, fun y g hy => by show a (g * y) + b (g * y) = a g + b g; rw [ha.2 y g hy, hb.2 y g hy]⟩
      zero_mem' := ⟨(spn {v} φ).zero_mem, fun y g _ => rfl⟩
      smul_mem' := fun c {a} ha => ⟨(spn {v} φ).smul_mem c ha.1, fun y g hy => by show c • a (g * y) = c • a g; rw [ha.2 y g hy]⟩ }
  have hfd : FiniteDimensional ℂ W := by
    have h1 := hadm1 k f φ {v} M hCl
    have h2 : {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} = (W : Set (G k f.n → ℂ)) := by
      ext ψ; simp only [Finset.coe_singleton]; rfl
    rw [h2, Submodule.span_eq] at h1
    exact h1
  have hφW : φ ∈ W := ⟨Submodule.subset_span ⟨1, ⟨by simp, fun u _ => by simp⟩, by simp⟩, hLvφ⟩
  have hnt : Nontrivial W := ⟨⟨⟨φ, hφW⟩, 0, fun h => hcf.ne (congrArg Subtype.val h)⟩⟩
  have hLj : ∀ x ∈ W, HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) x := fun x hx => (hlevj k v f.n M x).1 hx.2
  have hOn : ∀ y : GL (Fin f.n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := by
    intro y
    obtain ⟨j1, -, j3⟩ := (hcmp k f.n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  choose m _ hm using fun e' : ℤ => hfsum k v f.n μ (pv v M.val) e' ht0 _ (hTs R₁ hR₁p)
  have ioE : ∀ x ∈ W, ∀ e', LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' (TruncatedTraceCharacter₂ v f.n R₁)) x = ∑ y ∈ (m e').support, m e' y • fun g => x (g * finitePlaceEmbedding v y) := by
    intro x hx e'
    funext g; rw [hm e' (G k f.n) (finitePlaceEmbedding v) x (hLj x hx) g, Finsupp.sum, Finset.sum_apply]; rfl
  have ioW : ∀ x ∈ W, ∀ e', LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e' (TruncatedTraceCharacter₂ v f.n R₁)) x ∈ W := by
    intro x hx e'
    refine ⟨?_, (hlevj k v f.n M _).2 (hiolev k v f.n μ (pv v M.val) (G k f.n) (finitePlaceEmbedding v) x _ hlt.le ?_)⟩
    · rw [ioE x hx e']
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ x _ (hOn y) hx.1)
    · intro κ hκ z
      unfold restrictToDetValuation
      have hd : Valued.v (of (of.symm (κ.val * of z))).det = Valued.v (of z).det := by
        rw [Equiv.apply_symm_apply, Matrix.det_mul, map_mul, valued_det_of_mem_maximalCompact hκ.1, one_mul]
      rw [hd, ballChar_eq_indicatorChar, (hb.2.2 htR.le κ hκ z).1]
  have stab : ∀ x ∈ W, ∀ R ≥ R₁, ∀ e, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) x = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) x := by
    intro x hx R hR e
    obtain ⟨-, C, hC⟩ := exists_level_and_bound_of_mem_span hlevj hclsp v f φ hCl x hx.1
    funext g
    have h1 := hstR k v f.n μ (G k f.n) (finitePlaceEmbedding v) x _ ρ (pv v M.val) C R₁ R hρ ht0 hlt (hLj x hx) hC htR.ge (by rw [← htR]; exact mul_le_mul_of_nonneg_left hR htn.le) e g
    rw [ballChar_eq_indicatorChar, ← h1, ← ballChar_eq_indicatorChar]
  let T : ℤ → Module.End ℂ W := fun e =>
    { toFun := fun x => ⟨LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R₁)) x.val, ioW x.val x.2 e⟩
      map_add' := fun x y => Subtype.ext (by
        have := integralOperator_linear_of_level hfsum μ (finitePlaceEmbedding v) _ (hTs R₁ hR₁p) e x.val y.val 1 _ _ ht0 ht0 (hLj _ x.2) (hLj _ y.2)
        simpa using this)
      map_smul' := fun a x => Subtype.ext (by
        have := integralOperator_linear_of_level hfsum μ (finitePlaceEmbedding v) _ (hTs R₁ hR₁p) e x.val 0 a _ _ ht0 ht0 (hLj _ x.2) (fun κ _ g => rfl)
        rw [add_zero, ioZ, add_zero] at this
        exact this) }
  have hcomm : ∀ a b, Commute (T a) (T b) := by
    intro a b
    refine LinearMap.ext fun x => Subtype.ext ?_
    show LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation a (TruncatedTraceCharacter₂ v f.n R₁)) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation b (TruncatedTraceCharacter₂ v f.n R₁)) x.val) = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation b (TruncatedTraceCharacter₂ v f.n R₁)) (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation a (TruncatedTraceCharacter₂ v f.n R₁)) x.val)
    obtain ⟨⟨tx, htx, hLx⟩, Cx, hCx⟩ := exists_level_and_bound_of_mem_span hlevj hclsp v f φ hCl x.val x.2.1
    have hev : ∀ᶠ R : ℝ in atTop, ∀ y ∈ (m b).support, ∀ (e : ℤ) g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) (fun g => x.val (g * finitePlaceEmbedding v y)) g = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e (TruncatedTraceCharacter₂ v f.n R)) x.val (g * finitePlaceEmbedding v y) := by
      rw [Filter.eventually_all_finset]
      intro y _
      filter_upwards [hconj k v f.n μ (G k f.n) (finitePlaceEmbedding v) x.val _ ρ tx Cx y hρ htx hLx hCx] with R hR e g
      rw [ballChar_eq_indicatorChar]; exact hR e g
    obtain ⟨R, hR, hRge⟩ := (hev.and (eventually_ge_atTop R₁)).exists
    have hR0 : 0 < R := lt_of_lt_of_le hR₁p hRge
    rw [← stab _ (ioW x.val x.2 b) R hRge a, ioE x.val x.2 b, integralOperator_sum_smul hfsum hlevj hclsp v μ f φ hCl _ (hTs R hR0) a _ _ _ (fun y => translate_mem_translateSpan {v} φ x.val _ (hOn y) x.2.1),
      ioE _ (ioW x.val x.2 a) b]
    refine Finset.sum_congr rfl fun y hy => ?_
    refine congrArg (fun z : G k f.n → ℂ => m b y • z) ?_
    funext g
    rw [hR y hy a g, stab x.val x.2 R hRge a]
  obtain ⟨x, hx0, c, hc⟩ := hjev W ℤ T hcomm
  have hxne : x.val ≠ 0 := fun h => hx0 (Subtype.ext h)
  refine ⟨x.val, c, hclsp k f φ x.val {v} hCl x.2.1 hxne, ?_⟩
  filter_upwards [eventually_ge_atTop R₁] with R hR e g
  rw [stab x.val x.2 R hR e]
  have := congrArg Subtype.val (hc e)
  exact congrFun this g

end GeneralLinearForms.Proofs₂.LocalGammaSpanSum
