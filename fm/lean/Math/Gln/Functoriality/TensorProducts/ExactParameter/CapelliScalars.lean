import Gln.Functoriality.TensorProducts.ExactParameter.TranslateSpan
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
open AutomorphicRepComparison (Fa Fin' Pre Mod IsAdelicLieCompactSubmodule AtI IsCapelliFinite)
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt cj Pl)
open FontaineMazurTheory.E0
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {Pf : LocalFunctionSpaces S N}
  {P : RP K → Submodule ℂ (GL (Fin N) ℝ → ℂ)} {Q : CP K → Submodule ℂ (GL (Fin N) ℂ → ℂ)}
  {B : (ArchimedeanGL₃ K N → ℂ) →ₗ[ℂ] (GLFiniteAdeles K N → ℂ) →ₗ[ℂ] Fa K N}
theorem lie_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GLFin n 𝕜 →* H) (X : SquareMatrix₇ n 𝕜) (φ : H → ℂ) :
    RamanujanSelberg.lie j X φ = lieDerivativeAlong j X φ := rfl
theorem capelli_pure_real (hP : ∀ w, IsGK (P w)) (w : RP K) {z c : ℂ} (hc : ∀ f ∈ P w, capelli (.id _) z f = c • f) {f f'}
    (hf : ∀ w, f w ∈ P w) : capelli ((MonoidHom.fst _ _).comp (jR (ι := Fin N) w)) z (archimedeanPureTensor f f') = c • archimedeanPureTensor f f' := by
  have key := RamanujanSelberg.CapelliAdjointVector.cap_map (P w) (sR f f' w) (L := RamanujanSelberg.lie (MonoidHom.id _))
    (L' := RamanujanSelberg.lie ((MonoidHom.fst _ _).comp (jR (ι := Fin N) w))) (fun X φ hφ =>
      ⟨(hP w φ hφ).2.2.2 X, funext fun g => ((sR_has f f' w (hP w φ hφ).1 X g).deriv).symm⟩) z (hf w)
  rw [RamanujanSelberg.CapelliAdjointVector.cap_eq, RamanujanSelberg.CapelliAdjointVector.cap_eq, hc _ (hf w), map_smul, sR_eq, Function.update_eq_self] at key
  exact key.2.symm
theorem capelli_pure_complex (hQ : ∀ w, IsGK (Q w)) (w : CP K) {z c : ℂ} (hc : ∀ f ∈ Q w, capelli (.id _) z f = c • f) {f f'}
    (hf' : ∀ w, f' w ∈ Q w) : capelli ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) z (archimedeanPureTensor f f') = c • archimedeanPureTensor f f' := by
  have key := RamanujanSelberg.CapelliAdjointVector.cap_map (Q w) (sC f f' w) (L := RamanujanSelberg.lie (MonoidHom.id _))
    (L' := RamanujanSelberg.lie ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w))) (fun X φ hφ =>
      ⟨(hQ w φ hφ).2.2.2 X, funext fun g => ((sC_has f f' w (hQ w φ hφ).1 X g).deriv).symm⟩) z (hf' w)
  rw [RamanujanSelberg.CapelliAdjointVector.cap_eq, RamanujanSelberg.CapelliAdjointVector.cap_eq, hc _ (hf' w), map_smul, sC_eq, Function.update_eq_self] at key
  exact key.2.symm
theorem capelli_pure_complex_conj (hQ : ∀ w, IsGK (Q w)) (w : CP K) {z c : ℂ} (hc : ∀ f ∈ Q w, capelli (cj N) z f = c • f) {f f'}
    (hf' : ∀ w, f' w ∈ Q w) :
    capelli ((MonoidHom.fst _ _).comp ((jC (ι := Fin N) w).comp (cj N))) z (archimedeanPureTensor f f') = c • archimedeanPureTensor f f' := by
  have key := RamanujanSelberg.CapelliAdjointVector.cap_map (Q w) (sC f f' w) (L := RamanujanSelberg.lie (cj N))
    (L' := RamanujanSelberg.lie ((MonoidHom.fst _ _).comp ((jC (ι := Fin N) w).comp (cj N)))) (fun X φ hφ => by
      obtain ⟨Y, hY⟩ := RamanujanSelberg.CapelliAlongHomomorphism.cEx X
      have e1 : RamanujanSelberg.lie (cj N) X φ = lieDerivativeAlong (MonoidHom.id _) Y φ := funext fun g => by
        show deriv (fun t : ℝ => φ (g * cj N (matrixExpGL X t))) 0 = deriv (fun t : ℝ => φ (g * matrixExpGL Y t)) 0
        simp only [hY]
      have e2 : RamanujanSelberg.lie ((MonoidHom.fst _ _).comp ((jC (ι := Fin N) w).comp (cj N))) X (sC f f' w φ) =
          lieDerivativeAlong ((MonoidHom.fst _ _).comp (jC (ι := Fin N) w)) Y (sC f f' w φ) := funext fun g => by
        show deriv (fun t : ℝ => sC f f' w φ (g * (jC w (cj N (matrixExpGL X t))).1)) 0 =
          deriv (fun t : ℝ => sC f f' w φ (g * (jC w (matrixExpGL Y t)).1)) 0
        simp only [hY]
      refine ⟨e1 ▸ (hQ w φ hφ).2.2.2 Y, ?_⟩
      rw [e1, e2]
      exact funext fun g => ((sC_has f f' w (hQ w φ hφ).1 Y g).deriv).symm) z (hf' w)
  rw [RamanujanSelberg.CapelliAdjointVector.cap_eq, RamanujanSelberg.CapelliAdjointVector.cap_eq, hc _ (hf' w), map_smul, sC_eq, Function.update_eq_self] at key
  exact key.2.symm
theorem capB (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) {𝕜 : Type} [RCLike 𝕜]
    {j : GLFin N 𝕜 →* GK K N}
    (l : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ = lieDerivativeAlong j X (B F ξ))
    (m : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F ∈ ArchimedeanTensorSubmodule P Q ∧ ∀ g, HasDerivAt
      (fun t : ℝ => F (g * ((MonoidHom.fst _ _).comp j) (matrixExpGL X t))) (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F g) 0)
    {ξ} (hξ : ξ ∈ Pif Pf) (z : ℂ) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) :
    capelli j z (B F ξ) = B (capelli ((MonoidHom.fst _ _).comp j) z F) ξ := by
  have key := RamanujanSelberg.CapelliAdjointVector.cap_map (ArchimedeanTensorSubmodule P Q) (B.flip ξ) (L := RamanujanSelberg.lie ((MonoidHom.fst _ _).comp j)) (L' := RamanujanSelberg.lie j)
    (fun X v hv => ⟨(m X v hv).1, l X v hv ξ hξ⟩) z hF
  rw [RamanujanSelberg.CapelliAdjointVector.cap_eq, RamanujanSelberg.CapelliAdjointVector.cap_eq] at key
  exact key.2.symm
theorem isCapelliEigenfunction_of_mem_translateSpan (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) {𝕜 : Type} [RCLike 𝕜]
    {j : GLFin N 𝕜 →* GK K N} (g : AutomorphicRepComparison.CapelliOperators.Good j)
    (l : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ = lieDerivativeAlong j X (B F ξ))
    (m : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F ∈ ArchimedeanTensorSubmodule P Q ∧ ∀ g, HasDerivAt
      (fun t : ℝ => F (g * ((MonoidHom.fst _ _).comp j) (matrixExpGL X t))) (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F g) 0)
    (c : ℂ → ℂ) (hc : ∀ z f f', (∀ w, f w ∈ P w) → (∀ w, f' w ∈ Q w) →
      capelli ((MonoidHom.fst _ _).comp j) z (archimedeanPureTensor f f') = c z • archimedeanPureTensor f f') :
    ∀ φ ∈ TranslateSpan₃ Pf P Q B, IsCapelliEigenfunction j c φ := by
  refine isCapelliEigenfunction_of_mem_span ?_
  rintro _ ⟨h, F, hF, ξ, hξ, rfl⟩
  refine CE_rt_of_commute ?_ fun y => AutomorphicRepComparison.LocalComponent.comm_12 (g.ctr y) rfl
  have sp : B F ξ ∈ Submodule.span ℂ (B.flip ξ '' {F | ∃ f f', (∀ w, f w ∈ P w) ∧ (∀ w, f' w ∈ Q w) ∧ F = archimedeanPureTensor f f'}) := by
    rw [← Submodule.map_span]; exact ⟨F, hF, rfl⟩
  refine isCapelliEigenfunction_of_mem_span ?_ _ sp
  rintro _ ⟨_, ⟨f, f', a, b, rfl⟩, rfl⟩
  refine ⟨g.sa _ (hS.pre _ (pure_mem_archimedeanTensorSubmodule a b) ξ hξ).sm, fun z => ?_⟩
  show capelli j z (B (archimedeanPureTensor f f') ξ) = c z • B (archimedeanPureTensor f f') ξ
  rw [capB hS hP hQ l m hξ z (pure_mem_archimedeanTensorSubmodule a b), hc z f f' a b, map_smul, LinearMap.smul_apply]
theorem zf_of_mem_VV (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w))
    (hP' : ∀ w z, ∃ c : ℂ, ∀ f ∈ P w, capelli (.id _) z f = c • f)
    (hQ' : ∀ w z, ∃ c c' : ℂ, ∀ f ∈ Q w, capelli (.id _) z f = c • f ∧ capelli (cj N) z f = c' • f) :
    ∀ φ ∈ TranslateSpan₃ Pf P Q B, IsCapelliFinite φ := by
  choose cR hcR using hP'
  choose cC cD hcC using hQ'
  have R : ∀ w, ∀ φ ∈ TranslateSpan₃ Pf P Q B, IsCapelliEigenfunction (jR (ι := Fin N) w) (cR w) φ := fun w =>
    isCapelliEigenfunction_of_mem_translateSpan hS hP hQ (gd.1 w) (hS.lie.1 w) ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).1 w) (cR w) fun z f f' a b => capelli_pure_real hP w (hcR w z) a
  have C : ∀ w, ∀ φ ∈ TranslateSpan₃ Pf P Q B, IsCapelliEigenfunction (jC (ι := Fin N) w) (cC w) φ := fun w =>
    isCapelliEigenfunction_of_mem_translateSpan hS hP hQ (gd.2 w).1 (hS.lie.2 w).1 ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).2 w).1 (cC w) fun z f f' a b =>
      capelli_pure_complex hQ w (fun f hf => (hcC w z f hf).1) b
  have D : ∀ w, ∀ φ ∈ TranslateSpan₃ Pf P Q B, IsCapelliEigenfunction ((jC (ι := Fin N) w).comp (cj N)) (cD w) φ := fun w =>
    isCapelliEigenfunction_of_mem_translateSpan hS hP hQ (gd.2 w).2 (hS.lie.2 w).2 ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).2 w).2 (cD w) fun z f f' a b =>
      capelli_pure_complex_conj hQ w (fun f hf => (hcC w z f hf).2) b
  intro φ hφ
  have ms : ∀ ψ ∈ Submodule.span ℂ {φ}, ψ ∈ TranslateSpan₃ Pf P Q B := fun ψ hψ => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hψ; exact Submodule.smul_mem _ a hφ
  refine ⟨Submodule.span ℂ {φ}, inferInstance, Submodule.mem_span_singleton_self φ, fun w u ψ hψ => ?_, fun w =>
    ⟨fun u ψ hψ => ?_, fun u ψ hψ => ?_⟩⟩
  · rw [(R w ψ (ms ψ hψ)).2 u]; exact Submodule.smul_mem _ _ hψ
  · rw [(C w ψ (ms ψ hψ)).2 u]; exact Submodule.smul_mem _ _ hψ
  · rw [(D w ψ (ms ψ hψ)).2 u]; exact Submodule.smul_mem _ _ hψ
end FontaineMazurTheory.Q
