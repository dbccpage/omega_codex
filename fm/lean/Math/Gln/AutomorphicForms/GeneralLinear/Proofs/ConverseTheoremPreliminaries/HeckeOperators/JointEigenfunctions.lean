import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.SesquilinearForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {E : Submodule ℂ (AdelicBoundedContinuous k m)} {M : (Ad k)ˣ}

theorem sqrt_q_ne (B : AdeleComponentProperties k) (v : Pl k) : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have h1 := ((B.nrm v ϖ.val).2.1 1).1 hϖ
  have h2 : q v ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_zpow (-1 : ℤ) (by norm_num)] at h1
    exact ϖ.ne_zero (norm_eq_zero.1 h1)
  have h3 : 0 ≤ q v := by unfold q; exact Nat.cast_nonneg _
  exact ofReal_ne_zero.2 (Real.sqrt_pos.2 (lt_of_le_of_ne h3 h2.symm)).ne'

theorem sat (H : Hy E M) (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (hcos : St_cos) (hcm : SphericalHeckeGeneratorsCommute) (x : E) (hx0 : x ≠ 0)
    (hx : ∀ T : Module.End ℂ E, IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T → ∃ c : ℂ, T x = c • x) (v : Pl k) (hv : ‖pv v M.val‖ = 1) :
    ∃ a, Sat v (⇑x.1) a := by
  obtain ⟨ϖ0, hϖ0⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have hK := level_invariant_maximalCompact B C v M hv x.1 (H.vm _ x.2).2.2
  have hc : ∀ i, ∃ c : ℂ, i ≤ m → ∀ g, hecke v (blockScalarDiagonal i ϖ0) x.1 g = c * x.1 g := by
    intro i
    by_cases hi : i ≤ m
    · obtain ⟨T, hT⟩ := exH H hcos v ϖ0 i hv hϖ0 hi
      obtain ⟨c, hc⟩ := hx T (Or.inr ⟨v, ϖ0, i, hv, hϖ0, hi, hT⟩)
      refine ⟨c, fun _ g => ?_⟩
      rw [← hT, hc]; rfl
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  have hq := sqrt_q_ne B v
  obtain ⟨g0, hg0⟩ : ∃ g, x.1 g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (Subtype.ext (DFunLike.coe_injective (funext hcon)))
  have hc0 : c 0 = 1 := by
    have h1 := hc 0 (Nat.zero_le _) g0
    have h2 : (blockScalarDiagonal 0 ϖ0 : GL (Fin m) (v.adicCompletion k)) = 1 := by apply Units.ext; simp [blockScalarDiagonal]
    rw [h2, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.hecke_central v 1 (fun _ => by simp) _ hK, map_one, mul_one] at h1
    exact (mul_right_cancel₀ hg0 (by rw [one_mul]; exact h1)).symm
  obtain ⟨a, ha1, ha2⟩ := ex_esymm m (fun i => c i / ((√(q v) : ℝ) : ℂ) ^ (i * (m - i))) (by simp [hc0])
  refine ⟨a, ha1, hK, fun ϖ hϖ i hi g => ?_⟩
  rw [(hcm k m v ϖ0 i x.1 hϖ0 hi hK).2.1 ϖ hϖ, hc i hi g, ha2 i hi, mul_div_cancel₀ _ (pow_ne_zero _ hq)]

theorem main : St_base → SmoothVectors₃.AllRightTranslationProperties → SliceMeasureIntegration → ConvolutionPairingAdjoint → JointEigenvectorsSpan → SphericalHeckeGeneratorsCommute → HeckeOperatorTranspose → St_eig := by
  intro hb _ hslz hsa hje hcm had k _ _ _ m h M E hfd hMd hVM hE
  have B := hb.bas k
  have C := hb.cmp k m
  have hcos := hb.cos
  have := (hslz k m h).1
  have H : Hy E M := ⟨hVM, fun φ hφ z => (hE φ hφ).2.1 z, fun φ hφ => (hE φ hφ).2.2⟩
  obtain ⟨b, hbf⟩ := ex_form E
  have hspan := hje E b {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T} (fun x hx => pos H h hsa x (by rw [← hbf]; exact hx))
    (by
      rintro S (hS | hS) T (hT | hT)
      · exact commute_centralTranslation_centralTranslation hS hT
      · exact commute_centralTranslation_heckeOperator hS hT
      · exact (commute_centralTranslation_heckeOperator hT hS).symm
      · exact commute_heckeOperator_heckeOperator H B C hcos hcm hS hT)
    (by
      rintro T (hT | hT)
      · obtain ⟨S, hS, S', hS', e⟩ := adj_z H h hsa hT
        exact ⟨S, Or.inl hS, S', Or.inl hS', fun x y => by rw [hbf, hbf]; exact e x y⟩
      · obtain ⟨S, hS, S', hS', e⟩ := adj_h H h B C hcos had hT
        exact ⟨S, Or.inl hS, S', Or.inr hS', fun x y => by rw [hbf, hbf]; exact e x y⟩)
  intro φ hφ
  have h1 : (⟨φ, hφ⟩ : E) ∈ Submodule.span ℂ {x : E | ∀ T ∈ {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T}, ∃ c : ℂ, T x = c • x} :=
    hspan ▸ Submodule.mem_top
  have h2 : Submodule.span ℂ {x : E | ∀ T ∈ {T | IsCentralTranslation E T ∨ IsHeckeOperator₂ E M T}, ∃ c : ℂ, T x = c • x} ≤
      (Submodule.span ℂ {φ | φ ∈ E ∧ ∃ hφ, Pure ⟨m, h, φ, hφ⟩}).comap E.subtype := by
    refine Submodule.span_le.2 fun x hx => ?_
    show x.1 ∈ Submodule.span ℂ {φ | φ ∈ E ∧ ∃ hφ, Pure ⟨m, h, φ, hφ⟩}
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hcusp : IsCuspForm (⇑x.1) := by
      refine (hb.cusp k m x.1).2 x.1.continuous (hVM _ x.2).1 (fun z => ?_) ⟨‖x.1‖, x.1.norm_coe_le_norm⟩
        fun h0 => hx0 (Subtype.ext (DFunLike.coe_injective h0))
      obtain ⟨T, hT⟩ := exZ H z
      obtain ⟨c, hc⟩ := hx T (Or.inl ⟨z, hT⟩)
      refine ⟨c, fun g => ?_⟩
      have e : (T x).1 g = c * x.1 g := by rw [hc]; rfl
      rw [hT, rightTranslate_apply₅] at e
      rw [GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]; exact e
    refine Submodule.subset_span ⟨x.2, hcusp, ?_, ⟨M, hMd, (hVM _ x.2).2.2⟩, ?_⟩
    · show ∀ᶠ v in cofinite, ∃ a, Sat v (⇑x.1) a
      filter_upwards [GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae B M] with v hv
      exact sat H B C hcos hcm x hx0 hx v hv
    · let L : AdelicBoundedContinuous k m →ₗ[ℂ] (G k m → ℂ) := { toFun := fun f => ⇑f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have le : Submodule.span ℂ {ψ : G k m → ℂ | ∃ o, transposeInverse₃ o = o ∧ ψ = fun g => x.1 (g * jE o)} ≤ E.map L :=
        Submodule.span_le.2 fun f ⟨o, ho, hf⟩ => ⟨RightTranslationOperator₂ (jE o) x.1, (hE x.1 x.2).1 o ho, hf.symm ▸ rfl⟩
      exact Submodule.finiteDimensional_of_le le
  exact h2 h1

end GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan
