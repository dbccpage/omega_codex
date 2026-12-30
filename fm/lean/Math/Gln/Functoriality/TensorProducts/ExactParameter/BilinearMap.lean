import Gln.Functoriality.TensorProducts.ExactParameter.ModerateGrowth
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.E0
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open CharactersWithLocalConditions (Fld)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicRepComparison (AtI Fa Pre Fin')
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open RamanujanSelberg (cj)
variable {k : Fld} [NumberField k] {N : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {Pf : LocalFunctionSpaces S N} {𝒲 : Set (ArchimedeanGL₃ k N → ℂ)}
  {T : (ArchimedeanGL₃ k N → ℂ) → (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N} {P : RP k → Submodule ℂ (GL (Fin N) ℝ → ℂ)}
  {Q : CP k → Submodule ℂ (GL (Fin N) ℂ → ℂ)} {J : (ArchimedeanGL₃ k N → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ k N → ℂ)}
def prP (Pf : LocalFunctionSpaces S N) : (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] (GLFiniteAdeles k N → ℂ) :=
  (Pif Pf).subtype ∘ₗ (LinearMap.exists_extend (LinearMap.id : Pif Pf →ₗ[ℂ] Pif Pf)).choose
theorem prP_eq_self_of_mem {ξ} (h : ξ ∈ Pif Pf) : prP Pf ξ = ξ :=
  congrArg Subtype.val (LinearMap.congr_fun (LinearMap.exists_extend (LinearMap.id : Pif Pf →ₗ[ℂ] Pif Pf)).choose_spec ⟨ξ, h⟩)
theorem prP_mem (ξ) : prP Pf ξ ∈ Pif Pf := ((LinearMap.exists_extend (LinearMap.id : Pif Pf →ₗ[ℂ] Pif Pf)).choose ξ).2
def B1 (hT : EquivariantAutomorphicBilinearMap S 𝒲 Pf T) (hJ : JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J) : ArchimedeanTensorSubmodule P Q →ₗ[ℂ] (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N where
  toFun F := T (J F) ∘ₗ prP Pf
  map_add' F F' := LinearMap.ext fun ξ => by
    show T (J (F.1 + F'.1)) (prP Pf ξ) = T (J F.1) (prP Pf ξ) + T (J F'.1) (prP Pf ξ)
    rw [map_add]
    exact hT.add _ (hJ.mem _ F.2) _ (hJ.mem _ F'.2) (by rw [← map_add]; exact hJ.mem _ (F + F').2) _ (prP_mem ξ)
  map_smul' c F := LinearMap.ext fun ξ => by
    show T (J (c • F.1)) (prP Pf ξ) = c • T (J F.1) (prP Pf ξ)
    rw [map_smul]
    exact hT.smul c _ (hJ.mem _ F.2) (by rw [← map_smul]; exact hJ.mem _ (c • F).2) _ (prP_mem ξ)
theorem exB (hT : EquivariantAutomorphicBilinearMap S 𝒲 Pf T) (hJ : JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J) : ∃ B : (ArchimedeanGL₃ k N → ℂ) →ₗ[ℂ] (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N,
    ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B F ξ = T (J F) ξ := by
  obtain ⟨B, e⟩ := LinearMap.exists_extend (B1 hT hJ)
  refine ⟨B, fun F hF ξ hξ => ?_⟩
  have := LinearMap.congr_fun (LinearMap.congr_fun e ⟨F, hF⟩) ξ
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this]
  show T (J F) (prP Pf ξ) = _
  rw [prP_eq_self_of_mem hξ]
theorem dB {𝕜 : Type} [RCLike 𝕜] {B : (ArchimedeanGL₃ k N → ℂ) →ₗ[ℂ] (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N} (j : GL (Fin N) 𝕜 →* RamanujanSelberg.GK k N)
    (hB : ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B F ξ = T (J F) ξ) (hJm : ∀ F ∈ ArchimedeanTensorSubmodule P Q, J F ∈ 𝒲)
    (hm : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F ∈ ArchimedeanTensorSubmodule P Q)
    (hJl : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, Der j X (J F) (J (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F)))
    (hTd : ∀ X, ∀ W ∈ 𝒲, ∀ W' ∈ 𝒲, Der j X W W' → ∀ ξ ∈ Pif Pf, ∀ g,
      HasDerivAt (fun t : ℝ => T W ξ (g * j (matrixExpGL X t))) (T W' ξ g) 0) (X) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) {ξ} (hξ : ξ ∈ Pif Pf) :
    (∀ g, HasDerivAt (fun t : ℝ => B F ξ (g * j (matrixExpGL X t))) (B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ g) 0) ∧
      lieDerivativeAlong j X (B F ξ) = B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ := by
  have h : ∀ g, HasDerivAt (fun t : ℝ => B F ξ (g * j (matrixExpGL X t))) (B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ g) 0 :=
    fun g => by
      rw [hB _ (hm X F hF) ξ hξ, hB F hF ξ hξ]
      exact hTd X _ (hJm F hF) _ (hJm _ (hm X F hF)) (hJl X F hF) ξ hξ g
  exact ⟨h, funext fun g => (h g).deriv⟩
section slots
variable (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) (hT : EquivariantAutomorphicBilinearMap S 𝒲 Pf T) (hJ : JMap (ArchimedeanTensorSubmodule P Q) 𝒲 J)
  {B : (ArchimedeanGL₃ k N → ℂ) →ₗ[ℂ] (GLFiniteAdeles k N → ℂ) →ₗ[ℂ] Fa k N} (hB : ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B F ξ = T (J F) ξ)
include hP hQ hT hJ hB
theorem lieAt : AtI (K := k) (n := N) fun _ _ j => ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf,
    (∀ g, HasDerivAt (fun t : ℝ => B F ξ (g * j (matrixExpGL X t))) (B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ g) 0) ∧
      lieDerivativeAlong j X (B F ξ) = B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ := by
  have L := archimedeanTensorSubmodule_lieDeriv_stable hP hQ
  exact ⟨fun w X F hF ξ hξ => dB (jR w) hB hJ.mem (fun X F hF => (L.1 w X F hF).1) (hJ.lie.1 w) (hT.der.1 w) X hF hξ,
    fun w => ⟨fun X F hF ξ hξ => dB (jC w) hB hJ.mem (fun X F hF => ((L.2 w).1 X F hF).1) (hJ.lie.2 w).1 (hT.der.2 w).1 X hF hξ,
      fun X F hF ξ hξ => dB ((jC w).comp (RamanujanSelberg.cj N)) hB hJ.mem (fun X F hF => ((L.2 w).2 X F hF).1) (hJ.lie.2 w).2
        (hT.der.2 w).2 X hF hξ⟩⟩
theorem kkB : ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, ∀ κ ∈ ArchimedeanMaximalCompactGL k N, B (rt κ F) ξ = rt ((κ, 1) : RamanujanSelberg.GK k N) (B F ξ) :=
  fun F hF ξ hξ κ hκ => by
    rw [hB _ (rightTranslate_mem_archimedeanTensorSubmodule hP hQ hκ hF) ξ hξ, hB F hF ξ hξ, hJ.kk F hF κ hκ]
    exact hT.inf _ (hJ.mem F hF) ξ hξ κ
theorem smB (hS : SmoothOfClosedUnderRightDerivs) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) {ξ} (hξ : ξ ∈ Pif Pf) : RankinSelbergTheory.Sm (B F ξ) := by
  have D := lieAt hP hQ hT hJ hB
  have L := archimedeanTensorSubmodule_lieDeriv_stable hP hQ
  have lin := lieDeriv_linear_on_archimedeanTensorSubmodule hP hQ
  refine hS k N ((ArchimedeanTensorSubmodule P Q).map (B.flip ξ)) ?_ ⟨fun w φ hφ => ?_, fun w φ hφ => ?_⟩ _ ⟨F, hF, rfl⟩
  · rintro _ ⟨F', hF', rfl⟩
    have := (hT.au _ (hJ.mem F' hF') ξ hξ).1.cont
    rwa [← hB F' hF' ξ hξ] at this
  · obtain ⟨F', hF', rfl⟩ := hφ
    obtain ⟨l, hl⟩ := lin.1 w F' hF'
    have e : ∀ X, lieDerivativeAlong (jR w) X (B F' ξ) = B (lieDerivativeAlong ((MonoidHom.fst _ _).comp (jR w)) X F') ξ := fun X => (D.1 w X F' hF' ξ hξ).2
    refine ⟨fun X => ⟨?_, fun g => ?_⟩, ⟨((B.flip ξ).restrictScalars ℝ).comp l, fun X => ?_⟩⟩
    · show lieDerivativeAlong (jR w) X (B F' ξ) ∈ _
      rw [e]; exact ⟨_, (L.1 w X F' hF').1, rfl⟩
    · show HasDerivAt _ (lieDerivativeAlong (jR w) X (B F' ξ) g) 0
      rw [e]; exact (D.1 w X F' hF' ξ hξ).1 g
    · show lieDerivativeAlong (jR w) X (B F' ξ) = B (l X) ξ
      rw [e, hl]
  · obtain ⟨F', hF', rfl⟩ := hφ
    obtain ⟨l, hl⟩ := lin.2 w F' hF'
    have e : ∀ X, lieDerivativeAlong (jC w) X (B F' ξ) = B (lieDerivativeAlong ((MonoidHom.fst _ _).comp (jC w)) X F') ξ := fun X => ((D.2 w).1 X F' hF' ξ hξ).2
    refine ⟨fun X => ⟨?_, fun g => ?_⟩, ⟨((B.flip ξ).restrictScalars ℝ).comp l, fun X => ?_⟩⟩
    · show lieDerivativeAlong (jC w) X (B F' ξ) ∈ _
      rw [e]; exact ⟨_, ((L.2 w).1 X F' hF').1, rfl⟩
    · show HasDerivAt _ (lieDerivativeAlong (jC w) X (B F' ξ) g) 0
      rw [e]; exact ((D.2 w).1 X F' hF' ξ hξ).1 g
    · show lieDerivativeAlong (jC w) X (B F' ξ) = B (l X) ξ
      rw [e, hl]
theorem kfB {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) {ξ} (hξ : ξ ∈ Pif Pf) :
    IsRightTranslationFinite ((fun κ => ((κ, 1) : RamanujanSelberg.GK k N)) '' ArchimedeanMaximalCompactGL k N) (B F ξ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun κ => rt κ F) '' (ArchimedeanMaximalCompactGL k N : Set (ArchimedeanGL₃ k N)))) := finiteDimensional_span_compact_translates₂ hP hQ hF
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun κ => rt κ F) '' (ArchimedeanMaximalCompactGL k N : Set (ArchimedeanGL₃ k N)))).map
    (B.flip ξ)) (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨κ, hκ, rfl⟩, rfl⟩
  exact ⟨rt κ F, Submodule.subset_span ⟨κ, hκ, rfl⟩, kkB hP hQ hT hJ hB F hF ξ hξ κ hκ⟩
theorem preB (hS : SmoothOfClosedUnderRightDerivs) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) {ξ} (hξ : ξ ∈ Pif Pf) : Pre (B F ξ) := by
  have au := hT.au _ (hJ.mem F hF) ξ hξ
  rw [← hB F hF ξ hξ] at au
  exact ⟨⟨smB hP hQ hT hJ hB hS hF hξ, au.2.2, kfB hP hQ hT hJ hB hF hξ⟩, au.1.inv, mod_of_moderateGrowth au.2.1⟩
end slots
end FontaineMazurTheory.E0
namespace FontaineMazurTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicRepComparison (AtI Fa Pre Fin')
open UnitaryConverseTheorem (LocalFunctionSpaces Pif LocFam GLFiniteAdeles)
open E0
theorem asSl : AsSl := by
  intro hS k _ N S Pf 𝒲 T P Q J hP hQ hL hT hJ
  obtain ⟨B, hB⟩ := exB hT hJ
  have D := lieAt hP hQ hT hJ hB
  refine ⟨B, Slots.mk (fun F hF ξ hξ => preB hP hQ hT hJ hB hS hF hξ) (kkB hP hQ hT hJ hB)
    ⟨fun w X F hF ξ hξ => (D.1 w X F hF ξ hξ).2.symm, fun w => ⟨fun X F hF ξ hξ => ((D.2 w).1 X F hF ξ hξ).2.symm,
      fun X F hF ξ hξ => ((D.2 w).2 X F hF ξ hξ).2.symm⟩⟩ ?_ ?_⟩
  · intro F hF ξ hξ h hh
    rw [hB F hF _ (UnitaryConverseTheorem.rInv_Pif_of_locFam hL h ξ hξ), hB F hF ξ hξ]
    exact hT.fin _ (hJ.mem F hF) ξ hξ h hh
  · obtain ⟨F, hF, h0⟩ := hJ.ne
    obtain ⟨ξ, hξ, h1⟩ := hT.ne _ (hJ.mem F hF) h0
    exact ⟨F, hF, ξ, hξ, by rw [hB F hF ξ hξ]; exact h1⟩
end FontaineMazurTheory
