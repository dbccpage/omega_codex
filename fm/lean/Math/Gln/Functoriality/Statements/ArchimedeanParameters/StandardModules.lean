import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open NumberField Matrix Complex
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWeilGroup.ArchStandardModuleDictionary
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepComparison (SubquotientReceivesModule Fa)
open RamanujanSelberg (GK GLFin cj IsAdelicModelComparison)
open RamanujanSelberg.AdelicModelIsomorphism (real_unique complex_unique no_real_complex jInf_conj e_re e_co co_alg)
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL.Loc (cjG conjGL_conjGL₃ conjGL_mem_unitaryMaximalCompact exists_conjGL_expG_eq comp_cjG_mem_prin mem_prin_congr span_map chC_conj)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem receives_comp_conj {W V : Submodule ℂ (Fa K n)} (j : GLFin n ℂ →* GK K n) {P P' : Set (GLFin n ℂ → ℂ)}
    (hP : ∀ f ∈ P', f ∘ cj n ∈ P) (hP' : ∀ f ∈ P, f ∘ cj n ∈ P') (h : SubquotientReceivesModule W V j P) :
    SubquotientReceivesModule W V (j.comp (cj n)) P' := by
  obtain ⟨T, ⟨f, hf, t⟩, t2⟩ := h
  have c2 : ∀ g, cj n (cj n g) = g := conjGL_conjGL₃
  refine ⟨T ∘ₗ LinearMap.funLeft ℂ ℂ (cj n), ⟨f ∘ cj n, hP' f hf, fun z => t ?_⟩,
    fun y hy => ⟨(t2 _ (hP y hy)).1, fun k hk => ?_, fun X => ?_⟩⟩
  · have : (f ∘ cj n) ∘ cj n = f := funext fun x => by simp [c2]
    simpa [LinearMap.funLeft, Function.comp_def, c2] using z
  · show T (rt k y ∘ cj n) - rt (j (cj n k)) (T (y ∘ cj n)) ∈ W
    rw [show rt k y ∘ cj n = rt (cj n k) (y ∘ cj n) from funext fun x => by simp [rt, c2]]
    exact (t2 _ (hP y hy)).2.1 _ (conjGL_mem_unitaryMaximalCompact hk)
  · obtain ⟨Y, hY⟩ := exists_conjGL_expG_eq X
    have hY' : ∀ t, cj n (matrixExpGL X t) = matrixExpGL Y t := hY
    show T (lieDerivativeAlong (.id _) X y ∘ cj n) - lieDerivativeAlong (j.comp (cj n)) X (T (y ∘ cj n)) ∈ W
    rw [show lieDerivativeAlong (.id _) X y ∘ cj n = lieDerivativeAlong (.id _) Y (y ∘ cj n) from funext fun x => by simp [lieDerivativeAlong, ← hY', c2],
      show lieDerivativeAlong (j.comp (cj n)) X (T (y ∘ cj n)) = lieDerivativeAlong j Y (T (y ∘ cj n)) from funext fun x => by simp [lieDerivativeAlong, hY']]
    exact (t2 _ (hP y hy)).2.2 Y
theorem standardComplex_comp_conj {W V : Submodule ℂ (Fa K n)} (j : GLFin n ℂ →* GK K n) {φ : ComplexParameter₄} (h : IsStandardComplexParameter (SubquotientReceivesModule W V j) φ) :
    IsStandardComplexParameter (SubquotientReceivesModule W V (j.comp (cj n))) (cjC φ) := by
  obtain ⟨a, a1, rfl, h⟩ := h
  refine ⟨fun i => (-(a i).1, (a i).2), a1, Multiset.map_map _ _ _, receives_comp_conj j
    (span_map (LinearMap.funLeft ℂ ℂ (cj n)) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_cjG_mem_prin hf))
    (span_map (LinearMap.funLeft ℂ ℂ (cj n)) fun f hf => mem_prin_congr (fun i x hx => ?_) (comp_cjG_mem_prin hf)) h⟩
  · simp [chC_conj _ _ hx]
  · simp [chC_conj _ _ hx]
theorem real_comp {k : Type} [Field k] (σ : k ≃+* K) (τ : K →+* ℂ) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal ↔ (InfinitePlace.mk τ).IsReal := by
  rw [isReal_mk_iff, isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    refine RingHom.ext fun x => ?_
    have := DFunLike.congr_fun h (σ.symm x)
    simpa using this
  · intro h
    refine RingHom.ext fun x => ?_
    have := DFunLike.congr_fun h (σ x)
    simpa using this
theorem recAt_re (ρ : AutomorphicRepresentation.Rep K n) (τ : K →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ))
    (h : (InfinitePlace.mk τ).IsReal) :
    ρ.RecAt τ a ↔ ArchimedeanLanglandsParameter.IsRealParameterOf (ρ.Receives (RamanujanSelberg.infinitePlaceEmbedding _ (ringEquivRealOfIsReal h))) a := by
  refine ⟨fun H => H.1 _, fun H => ⟨fun E => ?_, fun E _ _ => (no_real_complex (ringEquivRealOfIsReal h) E).elim⟩⟩
  rwa [real_unique E (ringEquivRealOfIsReal h)]
theorem recAt_co (ρ : AutomorphicRepresentation.Rep K n) (τ : K →+* ℂ) (a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ))
    (E : (InfinitePlace.mk τ).Completion ≃+* ℂ) (cE : Continuous E) (hE : ∀ y : K, E (algebraMap K _ y) = τ y) :
    ρ.RecAt τ a ↔ ArchimedeanLanglandsParameter.IsComplexParameterOf (ρ.Receives (RamanujanSelberg.infinitePlaceEmbedding _ E)) a := by
  refine ⟨fun H => H.2 _ cE hE, fun H => ⟨fun b => (no_real_complex b E).elim, fun b cb hb => ?_⟩⟩
  rwa [complex_unique _ b E cb cE (fun x => (hb x).trans (hE x).symm)]
theorem ex_co {e : RamanujanSelberg.G K n ≃ₜ* GK K n} (he : IsAdelicModelComparison e) (τ : K →+* ℂ) (h : ¬ (InfinitePlace.mk τ).IsReal) :
    ∃ E : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous E ∧ (∀ y : K, E (algebraMap K _ y) = τ y) ∧
      ((τ = (InfinitePlace.mk τ).embedding ∧ ∀ g, e (RamanujanSelberg.infinitePlaceEmbedding _ E g) = jC ⟨_, not_isReal_iff_isComplex.1 h⟩ g) ∨
       (τ ≠ (InfinitePlace.mk τ).embedding ∧
        ∀ g, e (RamanujanSelberg.infinitePlaceEmbedding _ E g) = (jC ⟨_, not_isReal_iff_isComplex.1 h⟩).comp (cj n) g)) := by
  have c := not_isReal_iff_isComplex.1 h
  have cE : Continuous (ringEquivComplexOfIsComplex c) := (isometry_extensionEmbedding _).continuous
  have eE : ∀ x : K, ringEquivComplexOfIsComplex c (algebraMap K _ x) = (InfinitePlace.mk τ).embedding x :=
    fun x => co_alg ⟨_, c⟩ x
  by_cases t : τ = (InfinitePlace.mk τ).embedding
  · exact ⟨_, cE, fun x => (eE x).trans (DFunLike.congr_fun t x).symm, .inl ⟨t, e_co he ⟨_, c⟩⟩⟩
  · have t' : ComplexEmbedding.conjugate (InfinitePlace.mk τ).embedding = τ :=
      (mk_eq_iff.1 (mk_embedding (InfinitePlace.mk τ))).resolve_left fun q => t q.symm
    refine ⟨(ringEquivComplexOfIsComplex c).trans starRingAut, Complex.continuous_conj.comp cE, fun x => ?_,
      .inr ⟨t, fun k => ?_⟩⟩
    · have q := DFunLike.congr_fun t' x
      rw [ComplexEmbedding.conjugate_coe_eq, ← eE x] at q
      exact q
    · rw [jInf_conj]
      exact e_co he ⟨_, c⟩ _
theorem rv {e : RamanujanSelberg.G K n ≃ₜ* GK K n} {W V : Submodule ℂ (Fa K n)} {ρ : AutomorphicRepresentation.Rep K n}
    (hr : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) M, ρ.Receives j M ↔ SubquotientReceivesModule W V (e.toMulEquiv.toMonoidHom.comp j) M)
    {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* RamanujanSelberg.G K n) (j' : GLFin n 𝕜 →* GK K n) (h : ∀ x, e (j x) = j' x) :
    ρ.Receives j = SubquotientReceivesModule W V j' := by
  have c : e.toMulEquiv.toMonoidHom.comp j = j' := MonoidHom.ext h
  exact funext fun M => propext (c ▸ hr 𝕜 j M)
end ArchimedeanWeilGroup.ArchStandardModuleDictionary
namespace ArchimedeanWeilGroup
open ArchStandardModuleDictionary
theorem iStd (h : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) : AutomorphicRepComparison.ArchimedeanStandardModuleCompat := by
  intro h0 h2 k _ K _ _ σ n e ρ W V φ re co τ a he hW hV hM hI hS
  have hr := (((h2 h0 K n e he).2 W V).2.2 ρ hW hV).2.1
  by_cases hR : (InfinitePlace.mk τ).IsReal
  · have hR' := (real_comp σ τ).2 hR
    rw [recAt_re _ _ _ hR, rv hr _ (AutomorphicRepresentationsGL.jR ⟨_, hR⟩) (RamanujanSelberg.AdelicModelIsomorphism.e_re he ⟨_, hR⟩)]
    refine ((h.w3 K τ _ a n).1 (InfinitePlace.isReal_mk_iff.1 hR) _).2 ⟨_, hS.1 hR, ?_⟩
    rw [← hM.1 ⟨_, hR⟩ ⟨_, hR'⟩ (InfinitePlace.comap_mk _ _)]
    exact hI.1 hR'
  · have hR' := fun q => hR ((real_comp σ τ).1 q)
    have hI' := hI.2 hR'
    rw [hM.2 τ] at hI'
    have c := InfinitePlace.not_isReal_iff_isComplex.1 hR
    have hw := fun R => (h.w3 K τ _ a n).2 (fun q => hR (InfinitePlace.isReal_mk_iff.2 q)) R
    obtain ⟨E, cE, hE, ⟨t, hj⟩ | ⟨t, hj⟩⟩ := ex_co he τ hR
    · rw [recAt_co _ _ _ E cE hE, rv hr _ _ hj]
      refine (hw _).2 ⟨_, hS.2 c, ?_⟩
      rwa [AutomorphicRepComparison.atK, dif_neg hR, if_pos t] at hI'
    · rw [recAt_co _ _ _ E cE hE, rv hr _ _ hj]
      refine (hw _).2 ⟨_, standardComplex_comp_conj _ (hS.2 c), ?_⟩
      rwa [AutomorphicRepComparison.atK, dif_neg hR, if_neg t] at hI'
end ArchimedeanWeilGroup
end
