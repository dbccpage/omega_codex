import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormWellDefined
import Gln.Functoriality.Statements.ArchimedeanParameters.CombinedStatement
open Matrix MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.TrivialLanglandsQuotient
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def SmoothDeltaDensities (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Submodule ℂ (G 𝕜 n → ℂ) where
  carrier := {f | SmoothG f ∧ EqD f}
  zero_mem' := ⟨smoothG_const 0, fun b g _ => by simp⟩
  add_mem' := fun {f g} a b => ⟨smoothG_add₂ a.1 b.1, fun p x h => by
    simp only [Pi.add_apply, a.2 p x h, b.2 p x h, mul_add]⟩
  smul_mem' := fun c f a => ⟨smoothG_smul c a.1, fun p x h => by
    simp only [Pi.smul_apply, a.2 p x h, smul_eq_mul]; ring⟩
theorem sd_lie {f : G 𝕜 n → ℂ} (h : f ∈ SmoothDeltaDensities 𝕜 n) (X) : lD X f ∈ SmoothDeltaDensities 𝕜 n := by
  refine ⟨smoothG_lieDerivative h.1 X, fun b g hb => lD_eq_of_hasDerivAt ?_⟩
  have := (hasDerivAt_lD_of_smoothG h.1 X g).const_mul (∏ a, (‖b.val a a‖ : ℂ) ^ (2 * (dk 𝕜 : ℂ) * rhoB n a))
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [mul_assoc, h.2 b _ hb]
theorem rightTranslate_mem_smoothDeltaDensities {f : G 𝕜 n → ℂ} (h : f ∈ SmoothDeltaDensities 𝕜 n) (k) : SymplecticTransfer.rt k f ∈ SmoothDeltaDensities 𝕜 n :=
  ⟨smoothG_rightTranslate h.1 k, fun b g hb => by simp only [SymplecticTransfer.rt, mul_assoc, h.2 b _ hb]⟩
def maximalCompactIntegral : SmoothDeltaDensities 𝕜 n →ₗ[ℂ] ℂ where
  toFun f := ∫ k : MaximalCompactGL 𝕜 n, f.1 k ∂hm _
  map_add' f g := integral_add (C.integrable_maximalCompact_of_continuous ((C.continuous_of_smoothG₂ f.2.1).comp continuous_subtype_val)) (C.integrable_maximalCompact_of_continuous ((C.continuous_of_smoothG₂ g.2.1).comp continuous_subtype_val))
  map_smul' c f := integral_const_mul c _
theorem mem_SD_of_mem_prin {χ : Fin n → 𝕜 → ℂ} (hχ : ∀ a x, x ≠ 0 → χ a x = (‖x‖ : ℂ) ^ ((dk 𝕜 : ℂ) * rhoB n a))
    {f : G 𝕜 n → ℂ} (h : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ) : f ∈ SmoothDeltaDensities 𝕜 n := by
  refine ⟨h.1, fun b g hb => ?_⟩
  rw [h.2.2 b g hb]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have e := tri_ne hb a
  rw [hχ a _ e, ← Complex.cpow_add _ _ (by simpa using e)]
  congr 1
  ring
theorem core (χ : Fin n → 𝕜 → ℂ) (hq : ∀ a, IsQuasiCharacter₂ (χ a))
    (hχ : ∀ a x, x ≠ 0 → χ a x = (‖x‖ : ℂ) ^ ((dk 𝕜 : ℂ) * rhoB n a)) :
    ∃ E : (G 𝕜 n → ℂ) →ₗ[ℂ] ℂ, (∃ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ, E f ≠ 0) ∧
      ∀ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ, (∀ k, E (SymplecticTransfer.rt k f) = E f) ∧ ∀ X, E (lD X f) = 0 := by
  obtain ⟨E, hE⟩ := LinearMap.exists_extend (maximalCompactIntegral (𝕜 := 𝕜) (n := n))
  have ev {f} (h : f ∈ SmoothDeltaDensities 𝕜 n) : E f = ∫ k : MaximalCompactGL 𝕜 n, f k ∂hm _ := congrArg (fun L => L ⟨f, h⟩) hE
  have := isProbabilityMeasure_hm (MaximalCompactGL 𝕜 n)
  refine ⟨E, ?_, fun f hf => ?_⟩
  · obtain ⟨f, -, e2, -, e3⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.2 χ (fun _ => 1) hq (fun t ht tt k hk => by
      rw [Finset.prod_eq_one, one_mul]
      intro a _
      have e := LocalHarmonicAnalysis.Lr.B.norm_diag_eq_one_of_triangular_compact tt ht a
      rw [hχ a _ (tri_ne tt a), e]
      simp)
    have m : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ := e3 (smoothG_const 1) (Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ {fun _ : MaximalCompactGL 𝕜 n => (1 : ℂ)}) (Submodule.span_le.2 (by
        rintro _ ⟨k, rfl⟩
        exact Submodule.subset_span rfl)))
    refine ⟨f, m, ?_⟩
    rw [ev (mem_SD_of_mem_prin hχ m)]
    have : ∀ k : MaximalCompactGL 𝕜 n, f k = 1 := fun k => e2 k k.2
    simp [this]
  · have s := mem_SD_of_mem_prin hχ hf
    refine ⟨fun k => ?_, fun X => ?_⟩
    · rw [ev (rightTranslate_mem_smoothDeltaDensities s k), ev s]
      exact LocalHarmonicAnalysis.Lr.inv n f (C.continuous_of_smoothG₂ s.1) s.2 k
    · rw [ev (sd_lie s X)]
      exact C.inv_lie LocalHarmonicAnalysis.Lr.inv s.1 s.2 X
variable {F : Type} [Field F] [NumberField F]
theorem W_bot (π : AutomorphicRepresentation.Rep F n) (hV : π.V = Submodule.span ℂ {1}) : π.W = ⊥ := by
  by_contra h
  obtain ⟨w, hw, w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have lt := π.irr.2.2.1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hV ▸ lt.le hw)
  have c0 : c ≠ 0 := fun e => w0 (by simp [e])
  have : (1 : AutomorphicRepresentation.AdelicFunction F n) ∈ π.W := by simpa [smul_smul, c0] using π.W.smul_mem c⁻¹ hw
  exact lt.not_ge (hV ▸ (Submodule.span_le.2 (by simpa using this)))
theorem recv (π : AutomorphicRepresentation.Rep F n) (hV : π.V = Submodule.span ℂ {1}) (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n)
    (χ : Fin n → 𝕜 → ℂ) (hq : ∀ a, IsQuasiCharacter₂ (χ a))
    (hχ : ∀ a x, x ≠ 0 → χ a x = (‖x‖ : ℂ) ^ ((dk 𝕜 : ℂ) * rhoB n a))
    (M : Set (GL (Fin n) 𝕜 → ℂ)) (hM : ∀ f, f ∈ M ↔ f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite χ) : π.Receives j M := by
  obtain ⟨E, ⟨f₀, h0, e0⟩, hE⟩ := core χ hq hχ
  have hW := W_bot π hV
  refine ⟨(LinearMap.toSpanSingleton ℂ (AutomorphicRepresentation.AdelicFunction F n) 1).comp E, ⟨f₀, (hM _).2 h0, ?_⟩, fun f hf => ?_⟩
  · rw [hW]
    simpa using e0
  · obtain ⟨h1, h2⟩ := hE f ((hM _).1 hf)
    refine ⟨?_, fun k hk => ?_, fun X => ?_⟩
    · rw [hV]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · have : AutomorphicRepresentation.rt k f = SymplecticTransfer.rt k f := rfl
      rw [hW, Submodule.mem_bot, LinearMap.comp_apply, LinearMap.comp_apply, this, h1]
      funext g
      simp [AutomorphicRepresentation.rt, LinearMap.toSpanSingleton_apply]
    · have : RamanujanSelberg.lie (.id _) X f = lD X f := rfl
      rw [hW, Submodule.mem_bot, LinearMap.comp_apply, this, h2]
      funext g
      simp [RamanujanSelberg.lie, LinearMap.toSpanSingleton_apply]
theorem wt_of {τ : F →+* ℂ} (a : ArchimedeanLanglandsParameter.Param τ n) (ha : ∀ (x : ArchimedeanLanglandsParameter.W τ) (i : Fin n),
    a x (Pi.single i 1) = ((‖x.1.val‖ ^ ((n : ℝ) - 1 - 2 * i.val) : ℝ) : ℂ) • Pi.single i 1) :
    ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a (Pi.basisFun ℂ (Fin n)) (fun _ => 0) (rhoB n) := by
  refine ⟨fun x z i hz => ?_, fun p q h => ?_⟩
  · have z0 : z ≠ 0 := fun e => x.1.ne_zero (by rw [hz, e]; rfl)
    have nz : ‖x.1.val‖ = ‖z‖ := by rw [hz]; exact WeilGroupStructure.norm_complexUnitToQuat (Units.mk0 z z0)
    rw [Pi.basisFun_apply, ha, nz]
    congr 1
    rw [Complex.ofReal_cpow (norm_nonneg _)]
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, zpow_zero, one_mul, rhoB]
    congr 1
    push_cast
    ring
  · have : (p.val : ℝ) ≤ q.val := by exact_mod_cast h
    simp only [rhoB, Complex.sub_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re]
    linarith
theorem qR (i : Fin n) (x : ℝ) (hx : x ≠ 0) : ArchimedeanLanglandsParameter.realQuasiCharacter 0 (rhoB n i + ((0 : ℤ) : ℂ) / 2) x =
    (‖x‖ : ℂ) ^ ((dk ℝ : ℂ) * rhoB n i) := by
  simp [ArchimedeanLanglandsParameter.realQuasiCharacter, dk]
theorem qC (i : Fin n) (x : ℂ) (hx : x ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter 0 (rhoB n i) x =
    (‖x‖ : ℂ) ^ ((dk ℂ : ℂ) * rhoB n i) := by
  simp [ArchimedeanLanglandsParameter.complexQuasiCharacter, dk]
end ArchimedeanWeilGroup.TrivialLanglandsQuotient
namespace ArchimedeanWeilGroup
open ArchimedeanWeilGroup.TrivialLanglandsQuotient
theorem trivRep : ArchimedeanLanglandsParameter.TrivRep := by
  intro F _ _ n π τ a hV ha
  have hw := wt_of a ha
  refine ⟨fun e => ?_, fun e _ _ => ?_⟩
  · have hr : NumberField.ComplexEmbedding.IsReal τ :=
      NumberField.InfinitePlace.isReal_mk_iff.1 (ArchimedeanWeilGroup.ReciprocityRepEigenvalues.isReal_of e)
    refine ⟨Pi.basisFun ℂ (Fin n), fun _ => 0, AutomorphicRepresentationsGL.rhoB n, fun _ => 0, ⟨WeilGroupStructure.quatJUnit, WeilGroupStructure.j_mem τ hr⟩, rfl, hw, fun i => ⟨fun _ => ?_, by simp, by simp⟩, ?_⟩
    · have := ha ⟨WeilGroupStructure.quatJUnit, WeilGroupStructure.j_mem τ hr⟩ i
      rw [Pi.basisFun_apply, this]
      simp [WeilGroupStructure.norm_j]
    · refine recv π hV _ (fun i => ArchimedeanLanglandsParameter.realQuasiCharacter 0 (AutomorphicRepresentationsGL.rhoB n i + ((0 : ℤ) : ℂ) / 2)) (fun i => LocalHarmonicAnalysis.Lr.C.qcR _ _) (fun i x h => qR i x h) _ fun f => ?_
      rw [← (ArchimedeanWeilGroup.local_dictionary.1 ℝ n _).1]
      simp
  · refine ⟨Pi.basisFun ℂ (Fin n), fun _ => 0, AutomorphicRepresentationsGL.rhoB n, hw, ?_⟩
    refine recv π hV _ (fun i => ArchimedeanLanglandsParameter.complexQuasiCharacter 0 (AutomorphicRepresentationsGL.rhoB n i)) (fun i => LocalHarmonicAnalysis.Lr.C.qcC _ _) (fun i x h => qC i x h) _ fun f => ?_
    rw [← (ArchimedeanWeilGroup.local_dictionary.1 ℂ n _).1]
end ArchimedeanWeilGroup
end
