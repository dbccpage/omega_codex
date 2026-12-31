import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.Statement
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Traces
import Gln.Functoriality.TensorProducts.ExactParameter.FiniteGeneration
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Q
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open AutomorphicRepComparison (Fa Fin' Pre Mod IsAdelicLieCompactSubmodule AtI IsCapelliFinite IsIrreducibleAdelicSubquotient IsRep SubquotientReceivesModule)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt cj Pl)
open InducedModule (GenBy IsFinitelyGeneratedGK)
open FontaineMazurTheory.E0
theorem genBy_sph {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {P : Submodule ℂ (GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ)}
    {W : GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ} (h : UnitaryConverseTheorem.IsSphericalGenerator P W) : GenBy P {W} :=
  ⟨Set.singleton_subset_iff.2 h.1, fun Q' hQ' hr hs => le_antisymm hQ' (by
    rw [← h.2.2.2.2]
    exact Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hr g W (hs rfl)))⟩
theorem _root_.FontaineMazurTheory.existsIrreducibleSlotQuotient_holds : FontaineMazurTheory.ExistsIrreducibleSlotQuotient := by
  intro K _ _ N S Pf P Q B hP hQ hPf hg hS
  have hPi : ∀ w, IsGK (P w) := fun w => (hP w).1
  have hQi : ∀ w, IsGK (Q w) := fun w => (hQ w).1
  choose U0 hU0 hfd hK0 hg0 using fun w => (hP w).2.1
  choose U0' hU0' hfd' hK0' hg0' using fun w => (hQ w).2.1
  choose tR htR using fun w => (Submodule.fg_iff_finiteDimensional (U0 w)).2 (hfd w)
  choose tC htC using fun w => (Submodule.fg_iff_finiteDimensional (U0' w)).2 (hfd' w)
  have hsR : ∀ w, (↑(tR w) : Set (GL (Fin N) ℝ → ℂ)) ⊆ P w := by intro w φ h; exact hU0 w (by rw [← htR w]; exact Submodule.subset_span h)
  have hgR : ∀ w (U' : Submodule ℂ (GL (Fin N) ℝ → ℂ)), U' ≤ P w → IsGK U' → (↑(tR w) : Set (GL (Fin N) ℝ → ℂ)) ⊆ U' → U' = P w :=
    fun w U' h1 h2 h3 => hg0 w U' h1 h2 (by rw [← htR w]; exact Submodule.span_le.2 h3)
  have hsC : ∀ w, (↑(tC w) : Set (GL (Fin N) ℂ → ℂ)) ⊆ Q w := by intro w φ h; exact hU0' w (by rw [← htC w]; exact Submodule.subset_span h)
  have hgC : ∀ w (U' : Submodule ℂ (GL (Fin N) ℂ → ℂ)), U' ≤ Q w → IsGK U' → (↑(tC w) : Set (GL (Fin N) ℂ → ℂ)) ⊆ U' → U' = Q w :=
    fun w U' h1 h2 h3 => hg0' w U' h1 h2 (by rw [← htC w]; exact Submodule.span_le.2 h3)
  obtain ⟨G, hG, hGf, hGs⟩ : ∃ G : ∀ v : SymplecticTransfer.Pf K S, Set (GL (Fin N) (AdelicSymplecticBasics.Fv K v.1) → ℂ), (∀ v, GenBy (Pf v) (G v)) ∧
      (∀ v, (G v).Finite) ∧ ∀ᶠ v in cofinite, ∃ W0, G v = {W0} ∧ SymplecticTransfer.IsNormalizedSphericalGL W0 ∧ ∀ W' ∈ Pf v, SymplecticTransfer.IsNormalizedSphericalGL W' → W' = W0 := by
    refine ⟨fun v => if h : ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Pf v) W ∧ W 1 = 1 then {h.choose} else (hg v).choose, fun v => ?_, fun v => ?_,
      hPf.sph.mono fun v h => ⟨h.choose, by dsimp only; rw [dif_pos h], ⟨h.choose_spec.2, h.choose_spec.1.2.2.1⟩, fun W' hW' hs => ?_⟩⟩
    · by_cases h : ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Pf v) W ∧ W 1 = 1
      · dsimp only; rw [dif_pos h]; exact genBy_sph h.choose_spec.1
      · dsimp only; rw [dif_neg h]; exact (hg v).choose_spec.2
    · by_cases h : ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Pf v) W ∧ W 1 = 1
      · dsimp only; rw [dif_pos h]; exact Set.finite_singleton _
      · dsimp only; rw [dif_neg h]; exact (hg v).choose_spec.1
    · obtain ⟨c, hc⟩ := h.choose_spec.1.2.2.2.1 W' hW' hs.2
      have e : c = 1 := by
        have := congrFun hc 1
        rw [Pi.smul_apply, hs.1, h.choose_spec.2, smul_eq_mul, mul_one] at this
        exact this.symm
      rw [hc, e, one_smul]
  have pureG : ∀ x : UnitaryConverseTheorem.LocalFunctionFamily₃ S N, (∀ v, x v ∈ G v) → UnitaryConverseTheorem.Pure Pf x := fun x hx =>
    ⟨fun v => (hG v).1 (hx v), hGs.mono fun v ⟨W0, e, s, _⟩ => by
      have := hx v; rw [e, Set.mem_singleton_iff] at this; rw [this]; exact s⟩
  have fR : {f : RP K → GL (Fin N) ℝ → ℂ | ∀ w, f w ∈ (↑(tR w) : Set (GL (Fin N) ℝ → ℂ))}.Finite :=
    finite_pi_of_subsingleton_off_finite (fun w => (↑(tR w) : Set (GL (Fin N) ℝ → ℂ))) (fun w => (tR w).finite_toSet) Set.univ Set.finite_univ fun i h => absurd (Set.mem_univ i) h
  have fC : {f : CP K → GL (Fin N) ℂ → ℂ | ∀ w, f w ∈ (↑(tC w) : Set (GL (Fin N) ℂ → ℂ))}.Finite :=
    finite_pi_of_subsingleton_off_finite (fun w => (↑(tC w) : Set (GL (Fin N) ℂ → ℂ))) (fun w => (tC w).finite_toSet) Set.univ Set.finite_univ fun i h => absurd (Set.mem_univ i) h
  have fX : {x : UnitaryConverseTheorem.LocalFunctionFamily₃ S N | ∀ v, x v ∈ G v}.Finite := by
    obtain ⟨F, hF, hF'⟩ : ∃ F : Set (SymplecticTransfer.Pf K S), F.Finite ∧ ∀ v ∉ F, (G v).Subsingleton :=
      ⟨_, Filter.eventually_cofinite.1 hGs, fun v hv => by
        rw [Set.mem_ofPred_eq, not_not] at hv
        obtain ⟨W0, e, -⟩ := hv; rw [e]; exact Set.subsingleton_singleton⟩
    exact finite_pi_of_subsingleton_off_finite G hGf F hF hF'
  let Θ : (RP K → GL (Fin N) ℝ → ℂ) × (CP K → GL (Fin N) ℂ → ℂ) × UnitaryConverseTheorem.LocalFunctionFamily₃ S N → Fa K N := fun p => B (archimedeanPureTensor p.1 p.2.1) (UnitaryConverseTheorem.productOutside p.2.2)
  let C := {f : RP K → GL (Fin N) ℝ → ℂ | ∀ w, f w ∈ (↑(tR w) : Set (GL (Fin N) ℝ → ℂ))} ×ˢ
    ({f : CP K → GL (Fin N) ℂ → ℂ | ∀ w, f w ∈ (↑(tC w) : Set (GL (Fin N) ℂ → ℂ))} ×ˢ {x : UnitaryConverseTheorem.LocalFunctionFamily₃ S N | ∀ v, x v ∈ G v})
  have hC : C.Finite := fR.prod (fC.prod fX)
  have hWM : Submodule.span ℂ (Θ '' C) ≤ TranslateSpan₃ Pf P Q B := Submodule.span_le.2 (by
    rintro _ ⟨⟨f, f', x⟩, ⟨hf, hf', hx⟩, rfl⟩
    exact Submodule.subset_span ⟨1, _, pure_mem_archimedeanTensorSubmodule (fun w => hsR w (hf w)) (fun w => hsC w (hf' w)), _, (pureG x hx).mem,
      (rightTranslate_one_one _).symm⟩)
  have hne : TranslateSpan₃ Pf P Q B ≠ ⊥ := by
    obtain ⟨F, hF, ξ, hξ, h0⟩ := hS.ne
    intro e
    have : B F ξ ∈ TranslateSpan₃ Pf P Q B := Submodule.subset_span ⟨1, F, hF, ξ, hξ, (rightTranslate_one_one _).symm⟩
    rw [e, Submodule.mem_bot] at this
    exact h0 this
  have hgen : ∀ U, IsAdelicLieCompactSubmodule U → U ≤ TranslateSpan₃ Pf P Q B → Submodule.span ℂ (Θ '' C) ≤ U → U = TranslateSpan₃ Pf P Q B := fun U hU hUV hW =>
    le_antisymm hUV (all_in hU (gen_V hS hPi hQi hPf (fun w => (↑(tR w) : Set (GL (Fin N) ℝ → ℂ))) hsR hgR (fun w => (↑(tC w) : Set (GL (Fin N) ℂ → ℂ))) hsC hgC
      G hG hGs hU fun f f' x a b c => hW (Submodule.subset_span ⟨(f, f', x), ⟨a, b, c⟩, rfl⟩)))
  obtain ⟨V₀, hirr⟩ := InducedModule.TypeSpaceFiniteDim.irr_of_gen (stable_translateSpan hS hPi hQi) (Submodule.fg_span (hC.image Θ)) hWM hne hgen
  obtain ⟨f, f', x, hf, hf', hx, hout⟩ : ∃ f f' x, (∀ w, f w ∈ P w) ∧ (∀ w, f' w ∈ Q w) ∧ UnitaryConverseTheorem.Pure Pf x ∧
      B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∉ V₀ := by
    by_contra hc
    push Not at hc
    exact hirr.2.2.1.not_ge (all_in hirr.1 fun f f' x a b c => hc f f' x a b c)
  refine ⟨V₀, TranslateSpan₃ Pf P Q B, ⟨hirr, fun φ hφ => ⟨pre_V hS φ hφ, zf_of_mem_VV hS hPi hQi (fun w z => (hP w).2.2 z)
    (fun w z => (hQ w).2.2 z) φ hφ⟩⟩, fun w => ?_, fun w => ?_, fun v => ?_⟩
  · refine ⟨(B.flip (UnitaryConverseTheorem.productOutside x)) ∘ₗ sR f f' w, ⟨f w, hf w, ?_⟩, fun φ hφ => ⟨?_, fun k hk => ?_, fun X => ?_⟩⟩
    · show B (sR f f' w (f w)) (UnitaryConverseTheorem.productOutside x) ∉ V₀
      rwa [sR_eq, Function.update_eq_self]
    · exact Submodule.subset_span ⟨1, _, sR_mem hf hf' w hφ, _, hx.mem, (rightTranslate_one_one _).symm⟩
    · show B (sR f f' w (rt k φ)) (UnitaryConverseTheorem.productOutside x) - rt (jR w k) (B (sR f f' w φ) (UnitaryConverseTheorem.productOutside x)) ∈ V₀
      rw [realSlot_rightTranslate, hS.kk _ (sR_mem hf hf' w hφ) _ hx.mem _ (kR w hk), eR, sub_self]; exact zero_mem _
    · show B (sR f f' w (lieDerivativeAlong (MonoidHom.id _) X φ)) (UnitaryConverseTheorem.productOutside x) - lieDerivativeAlong (jR w) X (B (sR f f' w φ) (UnitaryConverseTheorem.productOutside x)) ∈ V₀
      rw [show sR f f' w (lieDerivativeAlong (MonoidHom.id _) X φ) = lieDerivativeAlong ((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) X (sR f f' w φ) from
        funext fun g => ((sR_has f f' w (hPi w φ hφ).1 X g).deriv).symm, hS.lie.1 w X _ (sR_mem hf hf' w hφ) _ hx.mem, sub_self]
      exact zero_mem _
  · refine ⟨(B.flip (UnitaryConverseTheorem.productOutside x)) ∘ₗ sC f f' w, ⟨f' w, hf' w, ?_⟩, fun φ hφ => ⟨?_, fun k hk => ?_, fun X => ?_⟩⟩
    · show B (sC f f' w (f' w)) (UnitaryConverseTheorem.productOutside x) ∉ V₀
      rwa [sC_eq, Function.update_eq_self]
    · exact Submodule.subset_span ⟨1, _, sC_mem hf hf' w hφ, _, hx.mem, (rightTranslate_one_one _).symm⟩
    · show B (sC f f' w (rt k φ)) (UnitaryConverseTheorem.productOutside x) - rt (jC w k) (B (sC f f' w φ) (UnitaryConverseTheorem.productOutside x)) ∈ V₀
      rw [complexSlot_rightTranslate, hS.kk _ (sC_mem hf hf' w hφ) _ hx.mem _ (kC w hk), eC, sub_self]; exact zero_mem _
    · show B (sC f f' w (lieDerivativeAlong (MonoidHom.id _) X φ)) (UnitaryConverseTheorem.productOutside x) - lieDerivativeAlong (jC w) X (B (sC f f' w φ) (UnitaryConverseTheorem.productOutside x)) ∈ V₀
      rw [show sC f f' w (lieDerivativeAlong (MonoidHom.id _) X φ) = lieDerivativeAlong ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) X (sC f f' w φ) from
        funext fun g => ((sC_has f f' w (hQi w φ hφ).1 X g).deriv).symm, (hS.lie.2 w).1 X _ (sC_mem hf hf' w hφ) _ hx.mem,
        sub_self]
      exact zero_mem _
  · refine ⟨(B (archimedeanPureTensor f f')) ∘ₗ UnitaryConverseTheorem.tensorExtensionAt x v, fun φ hφ => ⟨?_, fun g => ?_⟩, x v, hx.1 v, ?_⟩
    · exact Submodule.subset_span ⟨1, _, pure_mem_archimedeanTensorSubmodule hf hf', _, hx.tensorExtensionAt_mem_Pif v hφ, (rightTranslate_one_one _).symm⟩
    · show B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v (rt g φ)) = rt (finitePlaceEmbeddingGL v.1 g) (B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v φ))
      rw [← UnitaryConverseTheorem.rt_jF_extL_eq, hS.fin _ (pure_mem_archimedeanTensorSubmodule hf hf') _ (hx.tensorExtensionAt_mem_Pif v hφ) _ (UnitaryConverseTheorem.jF_snd_mem_GS v g), UnitaryConverseTheorem.one_prod_finiteEmbedding_snd]
    · show B (archimedeanPureTensor f f') (UnitaryConverseTheorem.tensorExtensionAt x v (x v)) ∉ V₀
      rwa [UnitaryConverseTheorem.tensorExtensionAt_self hx.2]
end FontaineMazurTheory.Q
