import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.Linearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedJointEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

open GeneralLinearForms.Proofs₂.IwahoriHeckeLinearity (Uo_map_add Uo_map_smul translateSpan_le_of_mem₃) in
theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → SatakeUniqueness.SatakeParametersUnique₂ → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef5 → SymmetricFunctions.St_cos → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.ClassClosedUnderSpan → ClassAdmissibility.ClassRightTranslate → ClassAdmissibility.ClassFiniteTranslateCombination → ClassAdmissibility.ClassInnerProductProperties → JointEigenvalueAnisotropicForm → St_vPt → CharacterIwahoriOperatorPreserves → CharacterIwahoriOperatorsCommute → IwahoriCharacterEigenform := by
  intro hq hq3 hsatU hbas hcmp hpsi hcusp hchar hmat hunim hcos hiwa hwl hco1 hco2 hlc hlc2 hlevj hclsp hclX hclA hipT hrz hvPt huI1 huI2 k _ _ _ _ v ϖ t ξ f ψ₀ c hϖ hCh hCl hI hU
  have hfd := hvPt k v f ψ₀ (Units.mk0 t hCh.1) hCl
  have hfixK : ∀ ψ : G k f.n → ℂ, IwX v t ξ ψ → LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) t ψ := by
    intro ψ hψ κ hκ y
    have hdiag : ∀ a, ‖κ.val a a - 1‖ ≤ ‖t‖ := fun a => by
      have := hκ.2 a a
      rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have hne : ∀ a, κ.val a a ≠ 0 := fun a h0 => by
      have := hdiag a
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith [hCh.2.1]
    rw [hψ κ hκ.1 (fun a => Units.mk0 _ (hne a)) (fun a => rfl) (fun a b hab => by
      have := hκ.2 a b
      rwa [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this) y]
    have : (∏ a : Fin f.n, ξ a (Units.mk0 _ (hne a)) : ℂˣ) = 1 := Finset.prod_eq_one fun a _ => hCh.2.2.1 a _ (hdiag a)
    rw [this]; simp
  set V : Submodule ℂ (G k f.n → ℂ) :=
    { carrier := {ψ | ψ ∈ spn {v} ψ₀ ∧ IwX v t ξ ψ}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨(spn {v} ψ₀).add_mem h1 h3, fun x hx d hd hl y => by simp only [Pi.add_apply, h2 x hx d hd hl y, h4 x hx d hd hl y, mul_add]⟩
      zero_mem' := ⟨(spn {v} ψ₀).zero_mem, fun _ _ _ _ _ _ => by simp⟩
      smul_mem' := by
        rintro r a ⟨h1, h2⟩
        exact ⟨(spn {v} ψ₀).smul_mem r h1, fun x hx d hd hl y => by simp only [Pi.smul_apply, h2 x hx d hd hl y, smul_eq_mul]; ring⟩ } with hV
  have hle : V ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} ψ₀ ∧ LocalZetaFunction.HasLevelAlong v (finitePlaceEmbedding v) (Units.mk0 t hCh.1).val ψ} := by
    rintro ψ ⟨h1, h2⟩
    exact Submodule.subset_span ⟨h1, hfixK ψ h2⟩
  haveI : FiniteDimensional ℂ V := @Submodule.finiteDimensional_of_le ℂ _ _ _ _ _ _ hfd hle
  have hmem : ∀ (a : Fin f.n) (ψ : V), IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1 ∈ V := by
    intro a ψ
    obtain ⟨k1, k2⟩ := huI1 k v f.n ϖ t ξ (a.val + 1) ψ.1 hϖ hCh a.isLt ψ.2.2
    exact ⟨translateSpan_le_of_mem₃ {v} ψ₀ ψ.1 ψ.2.1 k2, k1⟩
  set T : Fin f.n → Module.End ℂ V := fun a =>
    { toFun := fun ψ => ⟨IwahoriHeckeOperator₆ v ϖ (a.val + 1) ψ.1, hmem a ψ⟩
      map_add' := fun x y => Subtype.ext (Uo_map_add v ϖ _ _ _)
      map_smul' := fun r x => Subtype.ext (Uo_map_smul v ϖ _ r _) } with hT
  have hcomm : ∀ a b, Commute (T a) (T b) := fun a b => LinearMap.ext fun ψ => Subtype.ext
    (huI2 k v f.n ϖ t ξ (a.val + 1) (b.val + 1) ψ.1 hϖ hCh a.isLt b.isLt ψ.2.2)
  have hclV : ∀ ψ : V, ψ.1 ≠ 0 → InCuspidalClass f ψ.1 := fun ψ h0 => hclsp k f ψ₀ ψ.1 {v} hCl ψ.2.1 h0
  have hint : ∀ ψ ψ' : V, Integrable (fun g => ψ.1 g * conj (ψ'.1 g)) (mu0 k f.n) := by
    intro ψ ψ'
    by_cases h0 : ψ.1 = 0
    · simp [h0]
    by_cases h0' : ψ'.1 = 0
    · simp [h0']
    have := (hipT k f ψ.1 ψ'.1 (hclV ψ h0) (hclV ψ' h0')).1 1
    simpa using this
  set b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun ψ ψ' => ip ψ.1 ψ'.1)
    (fun a₁ a₂ a' => by
      simp only [ip, Submodule.coe_add, Pi.add_apply, add_mul]
      exact integral_add (hint a₁ a') (hint a₂ a'))
    (fun r a a' => by
      simp only [ip, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
      exact integral_const_mul _ _)
    (fun a a₁ a₂ => by
      simp only [ip, Submodule.coe_add, Pi.add_apply, map_add, mul_add]
      exact integral_add (hint a a₁) (hint a a₂))
    (fun r a a' => by
      simp only [ip, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      simp only; ring) with hb
  have hψV : ψ₀ ∈ V := ⟨Submodule.subset_span ⟨1, ⟨map_one _, fun u _ => map_one _⟩, by simp⟩, hI⟩
  have hψ0 : ψ₀ ≠ 0 := by obtain ⟨h, -⟩ := hCl; exact h.ne
  obtain ⟨ζ, hζ0, hζ⟩ := hrz V b (Fin f.n) T (fun a => c (a.val + 1)) ⟨ψ₀, hψV⟩
    (fun y hy => by
      by_contra h0
      have h1 : y.1 ≠ 0 := fun h => h0 (Subtype.ext h)
      exact (hipT k f y.1 y.1 (hclV y h1) (hclV y h1)).2.2 hy)
    hcomm (fun h => hψ0 (congrArg Subtype.val h))
    (fun a => Subtype.ext (hU (a.val + 1) (Nat.succ_pos _) a.isLt))
  have hζ1 : ζ.1 ≠ 0 := fun h => hζ0 (Subtype.ext h)
  refine ⟨ζ.1, ζ.2.1, hclV ζ hζ1, ζ.2.2, fun i hi hi' φ hφ hφI => ?_⟩
  have h2 := hζ ⟨i - 1, by omega⟩ ⟨φ, hφ, hφI⟩
  have h3 : b (T ⟨i - 1, by omega⟩ ⟨φ, hφ, hφI⟩) ζ = ip (IwahoriHeckeOperator₆ v ϖ i φ) ζ.1 := by
    show ip (IwahoriHeckeOperator₆ v ϖ (i - 1 + 1) φ) ζ.1 = _
    rw [show i - 1 + 1 = i by omega]
  rw [h3] at h2
  simp only [show i - 1 + 1 = i by omega] at h2
  exact h2

end GeneralLinearForms.Proofs₂.RamifiedJointEigenvector
