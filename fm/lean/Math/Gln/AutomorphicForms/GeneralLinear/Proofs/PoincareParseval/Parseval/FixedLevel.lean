import Gln.AutomorphicForms.GeneralLinear.Proofs.PoincareParseval.Parseval.EigenspaceSpan
import Mathlib.MeasureTheory.Measure.SeparableMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology InnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoincareParseval_par
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan GeneralLinearForms.Proofs₂.ArchimedeanVectorRealisation BoundedContinuousFunction
open GeneralLinearForms.Proofs₂.ConvolutionSpectralDecomposition (linear_levelSubspace_condition)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k] {M : (Ad k)ˣ} {α : G k m → ℝ}

theorem lvl (hb : St_base) (hrt : SmoothVectors₃.AllRightTranslationProperties) (hcm : SphericalHeckeGeneratorsCommute) (had : HeckeOperatorTranspose) (hsa : ConverseTheoremPreliminaries.ConvolutionPairingAdjoint) (h1 : KernelsHeckeCharacters.KernelConvolutionProperties) (god : KernelsHeckeCharacters.GodementBound) (sa2 : KernelsHeckeCharacters.St_sa2)
    (hhs : St_hs) (hpa : IwahoriForms.SymmetricEigenvectorParseval) (heig : ClassicalHecke.HeckeEigenformsSpanFiniteDim) (hm : 0 < m) (hM : IsModulus₂ Set.univ M) (K : KernelsHeckeCharacters.Ker M α) [IsFiniteMeasure (mu0 k m)] :
    ∃ e : ℕ → G k m → ℂ, (∀ i, e i = 0 ∨ IsCuspidalEigenform₂ hm (e i)) ∧ ∀ F : AdelicBoundedContinuous k m,
      ∑' i, ‖∫ g, F g * conj (e i g) ∂mu0 k m‖ₑ ^ 2 ≤ ENNReal.ofReal (‖toLp 2 (mu0 k m) ℂ F‖ ^ 2) ∧ (IsCuspidalFunction₂ F → IsPositiveScalarInvariant F → ∃ y : AdelicBoundedContinuous k m, ⇑y = cv α (cv α (cv α (cv α F))) ∧
        ENNReal.ofReal (‖toLp 2 (mu0 k m) ℂ F‖ ^ 2 - ‖toLp 2 (mu0 k m) ℂ F - toLp 2 (mu0 k m) ℂ y‖ ^ 2) ≤ ∑' i, ‖∫ g, F g * conj (e i g) ∂mu0 k m‖ₑ ^ 2) := by
  have B := hb.bas k
  have C := hb.cmp k m
  obtain ⟨V, hVc, hV⟩ := linear_levelSubspace_condition (k := k) (m := m) hb.avg M
  obtain ⟨C0, hC0, hC⟩ := norm_convolution_le_integral_of_godement god hm K
  have cvB : ∀ F : AdelicBoundedContinuous k m, IsCuspidalFunction₂ F → IsPositiveScalarInvariant F → ∃ w' ∈ V, ⇑w' = cv α F := fun F hc hz => by
    obtain ⟨c1, c2, c3, c4, -⟩ := h1 k m M α F K F.continuous
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (cv α F) c1 _ (hC F hc hz), (hV _).2 ⟨c3 hc, c4 hz, c2⟩, rfl⟩
  obtain ⟨A, C1, -, hA, hbd, hsym⟩ := exA god sa2 hm K V fun w hw =>
    ⟨((hV w).1 hw).1, ((hV w).1 hw).2.1, cvB w ((hV w).1 hw).1 ((hV w).1 hw).2.1⟩
  obtain ⟨hfd, -⟩ := hhs (G k m) (mu0 k m) V A C1 hVc hbd hsym
  have H : Hy V M := hyV hb hrt hcm V hV
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 (mu0 k m)) := inferInstance
  obtain ⟨j, hj⟩ : ∃ j : V →ₗ[ℂ] Lp ℂ 2 (mu0 k m), ∀ x, j x = toLp 2 (mu0 k m) ℂ x.1 := ⟨(toLp 2 (mu0 k m) ℂ).toLinearMap ∘ₗ V.subtype, fun _ => rfl⟩
  have inn : ∀ (x : V) (F : AdelicBoundedContinuous k m), ⟪j x, toLp 2 (mu0 k m) ℂ F⟫_ℂ = ∫ g, F g * conj (x.1 g) ∂mu0 k m := fun x F => by
    rw [hj]; exact BoundedContinuousFunction.inner_toLp _ _ _
  have inn' : ∀ x y : V, ⟪j x, j y⟫_ℂ = ∫ g, y.1 g * conj (x.1 g) ∂mu0 k m := fun x y => by rw [← inn, hj y]
  have two : ∀ T S S' : Module.End ℂ V, (IsCentralTranslation V S ∨ IsHeckeOperator₂ V M S) → (IsCentralTranslation V S' ∨ IsHeckeOperator₂ V M S') → (∀ x y : V, ∫ g, (T x).1 g * conj (y.1 g) ∂mu0 k m =
      ∫ g, x.1 g * conj ((S (S' y)).1 g) ∂mu0 k m) → ∀ y ∈ JointEigenvectors₂ {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A, ∃ d : ℂ, ∀ x, ⟪j y, j (T x)⟫_ℂ = d * ⟪j y, j x⟫_ℂ := by
    intro T S S' hS hS' e y hy
    obtain ⟨c, hc⟩ := hy.1 S hS
    obtain ⟨c', hc'⟩ := hy.1 S' hS'
    refine ⟨conj (c' * c), fun x => ?_⟩
    rw [inn', e, ← inn', hc', map_smul, hc, smul_smul, map_smul, inner_smul_left]
  obtain ⟨e, he, hF⟩ := exists_seq_joint_eigenvectors_bessel j {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A (by
    rintro T (rfl | hT | hT) y hy
    · obtain ⟨c, -, hc⟩ := hy.2
      refine ⟨conj c, fun x => ?_⟩
      rw [inn', hsym, ← inn', hc, map_smul, inner_smul_left]
    · obtain ⟨S, hS, S', hS', e⟩ := adj_z H hm hsa hT
      exact two T S S' (Or.inl hS) (Or.inl hS') e y hy
    · obtain ⟨S, hS, S', hS', e⟩ := adj_h H hm B C hb.cos had hT
      exact two T S S' (Or.inl hS) (Or.inr hS') e y hy) hfd
  refine ⟨fun i => (e i).1, fun i => ?_, fun F => ?_⟩
  · rcases he i with h0 | ⟨h0, hJ⟩
    · left; beta_reduce; rw [h0]; rfl
    · exact Or.inr (gf B hm hM (isCuspForm_of_common_eigenvector hb H _ h0 hJ.1) (H.vm _ (e i).2).2.1 (H.vm _ (e i).2).2.2 fun u hu => sat H B C hb.cos hcm _ h0 hJ.1 u hu)
  obtain ⟨b1, b2⟩ := hF (toLp 2 (mu0 k m) ℂ F)
  simp only [inn] at b1 b2
  refine ⟨b1, fun hc hz => ?_⟩
  obtain ⟨w, hw, ew⟩ := cvB F hc hz
  refine ⟨(A (A (A ⟨w, hw⟩))).1, by rw [hA, hA, hA, ← ew], b2 _ ?_⟩
  have sub : (toLp 2 (mu0 k m) ℂ) '' closure (Subtype.val '' (Submodule.span ℂ (JointEigenvectors₂ {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A) : Set V)) ⊆
      closure (j '' (Submodule.span ℂ (JointEigenvectors₂ {T | IsCentralTranslation V T ∨ IsHeckeOperator₂ V M T} A) : Set V)) := by
    refine (image_closure_subset_closure_image (toLp 2 (mu0 k m) ℂ).continuous).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, hj x⟩
  refine sub ⟨_, Metric.mem_closure_iff.2 fun ε hε => ?_, rfl⟩
  obtain ⟨T, x, hx, hd⟩ := hpa (G k m) (mu0 k m) V A C1 hVc hbd hsym ⟨w, hw⟩ ε hε
  refine ⟨_, ⟨∑ c ∈ T, x c, Submodule.sum_mem _ fun c hc => mem_span_joint_eigenvectors_of_mem_eigenspace hb hrt hcm h1 heig hm hM K V hV A hA c (hx c hc).1 (hfd c (hx c hc).1) _ (hx c hc).2, rfl⟩, ?_⟩
  rw [dist_eq_norm, Submodule.coe_sum]; exact hd

end GeneralLinearForms.Proofs₂.PoincareParseval_par
