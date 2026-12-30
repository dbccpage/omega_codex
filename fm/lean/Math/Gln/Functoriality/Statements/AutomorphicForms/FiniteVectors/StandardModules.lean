import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin cj)
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
namespace Uf
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem locPart (π : Cusp K (Fin n)) (v : RamanujanSelberg.Pl K) : ∃ j : (π.loc v).Y →ₗ[ℂ] Fa K n, j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧
    ∀ g y, j ((π.loc v).π g y) = rt (finitePlaceEmbeddingGL v g) (j y) := by
  obtain ⟨φ, hφ, φ0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  obtain ⟨ρ, hg, ha, hs⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  have ex : ∃ j : ρ.Y →ₗ[ℂ] Fa K n, (∀ y, j y ∈ π.fin) ∧ (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra! c
    refine φ0 ((Submodule.mem_bot ℂ).1 ((Submodule.span_le (p := ⊥)).2 ?_ (hs hφ)))
    rintro _ ⟨j, c1, c2, y, rfl⟩
    simp [c j c1 c2]
  obtain ⟨j, j1, j2, j0⟩ := ex
  obtain ⟨e, he⟩ := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.1 ρ ⟨hg, j, j0, fun y => (j1 y).1, j2⟩
  refine ⟨j ∘ₗ e.symm.toLinearMap, fun z => j0 (LinearMap.ext fun y => ?_), fun y => j1 _, fun g y => ?_⟩
  · simpa using DFunLike.congr_fun z (e y)
  · have : e.symm ((π.loc v).π g y) = ρ.π g (e.symm y) := by
      rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, j2]
section arch
variable {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H]
theorem spanOf (j : GLFin n 𝕜 →* H) {V : Submodule ℂ (H → ℂ)} {F : Set (H → ℂ)} {M : Submodule ℂ (GLFin n 𝕜 → ℂ)}
    (hM : IsIrreducibleAdmissibleLieKModule M) (hc : ∀ P : Submodule ℂ (GLFin n 𝕜 → ℂ), IsGK P → (Maps j P V ↔ Maps (MonoidHom.id _) P M))
    (hs : F ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j M V T ∧ (∀ f ∈ M, T f ∈ F) ∧ φ ∈ M.map T})
    (P : Submodule ℂ (GLFin n 𝕜 → ℂ)) (hP : IsGK P) (h : Maps j P V) :
    F ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j P V T ∧ (∀ f ∈ P, T f ∈ F) ∧ φ ∈ P.map T} := by
  obtain ⟨T0, t0, f0⟩ := (hc P hP).1 h
  refine hs.trans (Submodule.span_le.2 ?_)
  rintro φ ⟨T, t1, t2, m, hm, rfl⟩
  refine Submodule.subset_span ?_
  obtain ⟨f, hf, rfl⟩ := LocalHarmonicAnalysis.Lr.G.onto hP hM t0 f0 m hm
  refine ⟨T ∘ₗ T0, fun y hy => ⟨(t1 _ (t0 y hy).1).1, fun k hk => ?_, fun X g => ?_⟩,
    fun y hy => t2 _ (t0 y hy).1, f, hf, rfl⟩
  · have e : T0 (rt k y) = rt k (T0 y) := (t0 y hy).2.1 k hk
    simp only [LinearMap.comp_apply, e]
    exact (t1 _ (t0 y hy).1).2.1 k hk
  · have e : lieDerivativeAlong (MonoidHom.id _) X (T0 y) = T0 (lieDerivativeAlong (MonoidHom.id _) X y) :=
      funext fun g' => ((t0 y hy).2.2 X g').deriv
    have d := (t1 _ (t0 y hy).1).2.2 X g
    rw [e] at d
    exact d
theorem trMap (θ : GLFin n 𝕜 →* GLFin n 𝕜) (h2 : ∀ g, θ (θ g) = g) (hK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), θ k ∈ UnitaryMaximalCompact 𝕜 (Fin n))
    (hX : ∀ X, ∃ Y, ∀ t, θ (matrixExpGL X t) = matrixExpGL Y t) {j j' : GLFin n 𝕜 →* H} (hj : ∀ g, j' g = j (θ g))
    {V : Submodule ℂ (H → ℂ)} {P P' : Submodule ℂ (GLFin n 𝕜 → ℂ)} (hP : ∀ f ∈ P', f ∘ θ ∈ P) {T}
    (h : IsGKModuleMap j P V T) : IsGKModuleMap j' P' V (T ∘ₗ LinearMap.funLeft ℂ ℂ θ) := by
  refine fun f hf => ⟨(h _ (hP f hf)).1, fun k hk => ?_, fun X g => ?_⟩
  · have e : rt k f ∘ θ = rt (θ k) (f ∘ θ) := funext fun x => by simp [rt, h2]
    show T (rt k f ∘ θ) = rt (j' k) (T (f ∘ θ))
    rw [e, (h _ (hP f hf)).2.1 _ (hK k hk), hj]
  · obtain ⟨Y, hY⟩ := hX X
    have hY' : ∀ t, θ (matrixExpGL Y t) = matrixExpGL X t := fun t => by rw [← hY, h2]
    have e : lieDerivativeAlong (MonoidHom.id _) Y (f ∘ θ) = lieDerivativeAlong (MonoidHom.id _) X f ∘ θ := funext fun x => by
      simp [lieDerivativeAlong, hY']
    have d := (h _ (hP f hf)).2.2 Y g
    rw [e] at d
    simp only [hj, hY]
    exact d
theorem isGK_map_funLeft (θ : GLFin n 𝕜 →* GLFin n 𝕜) (hsm : ∀ f : GLFin n 𝕜 → ℂ, SmoothG f → SmoothG (f ∘ θ))
    (hK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), θ k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (hX : ∀ X, ∃ Y, ∀ t, θ (matrixExpGL X t) = matrixExpGL Y t)
    {P : Submodule ℂ (GLFin n 𝕜 → ℂ)} (hP : IsGK P) : IsGK (P.map (LinearMap.funLeft ℂ ℂ θ)) := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨a, b, c, d⟩ := hP f hf
  refine ⟨hsm _ a, AutomorphicRepresentationsGL.Loc.finiteUnder_semilinear_map b (LinearMap.funLeft ℂ ℂ θ) fun k hk => ⟨θ k, hK k hk, 1, funext fun x => ?_⟩,
    fun k hk => ⟨rt (θ k) f, c _ (hK k hk), funext fun x => ?_⟩, fun X => ?_⟩
  · simp [rt, LinearMap.funLeft_apply]
  · simp [rt, LinearMap.funLeft_apply]
  · obtain ⟨Y, hY⟩ := hX X
    exact ⟨lieDerivativeAlong (MonoidHom.id _) Y f, d Y, funext fun x => by simp [lieDerivativeAlong, LinearMap.funLeft_apply, hY]⟩
theorem spanTr (θ : GLFin n 𝕜 →* GLFin n 𝕜) (hsm : ∀ f : GLFin n 𝕜 → ℂ, SmoothG f → SmoothG (f ∘ θ)) (h2 : ∀ g, θ (θ g) = g)
    (hK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), θ k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (hX : ∀ X, ∃ Y, ∀ t, θ (matrixExpGL X t) = matrixExpGL Y t)
    (j : GLFin n 𝕜 →* H) {V : Submodule ℂ (H → ℂ)} {F : Set (H → ℂ)}
    (hC : ∀ P : Submodule ℂ (GLFin n 𝕜 → ℂ), IsGK P → Maps j P V →
      F ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap j P V T ∧ (∀ f ∈ P, T f ∈ F) ∧ φ ∈ P.map T})
    (P : Submodule ℂ (GLFin n 𝕜 → ℂ)) (hP : IsGK P) (h : Maps (j.comp θ) P V) :
    F ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (j.comp θ) P V T ∧ (∀ f ∈ P, T f ∈ F) ∧ φ ∈ P.map T} := by
  obtain ⟨T, t, f, hf, f0⟩ := h
  have back : ∀ f ∈ P.map (LinearMap.funLeft ℂ ℂ θ), f ∘ θ ∈ P := by
    rintro _ ⟨g, hg, rfl⟩
    have : (LinearMap.funLeft ℂ ℂ θ g) ∘ θ = g := funext fun x => by simp [LinearMap.funLeft_apply, h2]
    rwa [this]
  have fw : ∀ f ∈ P, f ∘ θ ∈ P.map (LinearMap.funLeft ℂ ℂ θ) := fun f hf => ⟨f, hf, rfl⟩
  have hm : Maps j (P.map (LinearMap.funLeft ℂ ℂ θ)) V := by
    refine ⟨T ∘ₗ LinearMap.funLeft ℂ ℂ θ, trMap θ h2 hK hX (j := j.comp θ) (j' := j) (fun g => by simp [h2]) back t,
      f ∘ θ, fw f hf, fun z => f0 ?_⟩
    have : LinearMap.funLeft ℂ ℂ θ (f ∘ θ) = f := funext fun x => by simp [LinearMap.funLeft_apply, h2]
    simpa [this] using z
  refine (hC _ (isGK_map_funLeft θ hsm hK hX hP) hm).trans (Submodule.span_mono ?_)
  rintro φ ⟨T', a, b, m, ⟨f', hf', rfl⟩, rfl⟩
  exact ⟨T' ∘ₗ LinearMap.funLeft ℂ ℂ θ, trMap θ h2 hK hX (j := j) (j' := j.comp θ) (fun _ => rfl) fw a,
    fun f hf => b _ (fw f hf), f', hf', rfl⟩
end arch
section core
open LocalHarmonicAnalysis.Lr AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors
theorem real_standardModule_map_finiteVectors (π : Cusp K (Fin n)) (w) : ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ (∀ P : Submodule ℂ (GLFin n ℝ → ℂ), IsGK P →
    (Maps (jR w) P π.1 ↔ Maps (MonoidHom.id _) P M)) ∧
    π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  have hF := LocalHarmonicAnalysis.flathAll
  have hA := heckeAbs
  have hI := AutomorphicRepresentationsGL.inv
  obtain ⟨M, m0, m1, m2⟩ := flR π w
  refine ⟨M, m1, fun P hP => ?_, m2⟩
  refine arch_core hA hI π (jR w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
    ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.1 w by fun_prop) continuous_const)) inf_le_left
    (fun g k hk => ?_) (fun k hk => ?_) (hF K n π).ne m1 m2 hP
  · refine ((continuous_pi fun w' => ?_).prodMk continuous_const).prodMk continuous_const
    by_cases e : w' = w
    · subst e; simpa using continuous_id'
    · simpa [e] using continuous_const
  · refine Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [jR])) (by simp [jR])
    by_cases e : w' = w
    · subst e; simp [show k.1.1 w' = 1 from hk.2]
    · simp [jR, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun w' => ?_, fun _ => one_mem _, one_mem _⟩)), by simp [jR]⟩
    by_cases e : w' = w
    · subst e; simpa [jR] using (mem_adelicMaximalCompact.1 hk).1 w'
    · simp [jR, e]
theorem coreC' (π : Cusp K (Fin n)) (w) : ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ (∀ P : Submodule ℂ (GLFin n ℂ → ℂ), IsGK P →
    (Maps (jC w) P π.1 ↔ Maps (MonoidHom.id _) P M)) ∧
    π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jC w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  have hF := LocalHarmonicAnalysis.flathAll
  have hA := heckeAbs
  have hI := AutomorphicRepresentationsGL.inv
  obtain ⟨M, m0, m1, m2⟩ := flC π w
  refine ⟨M, m1, fun P hP => ?_, m2⟩
  refine arch_core hA hI π (jC w) ?_ (StandardMaximalCompactAdelic K n ⊓ ((Pi.evalMonoidHom _ w).comp
    ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_eq (show Continuous fun g : GA K (Fin n) => g.1.2 w by fun_prop) continuous_const)) inf_le_left (fun g k hk => ?_) (fun k hk => ?_)
    (hF K n π).ne m1 m2 hP
  · refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
    by_cases e : w' = w
    · subst e; simpa using continuous_id'
    · simpa [e] using continuous_const
  · refine Prod.ext (Prod.ext (by simp [jC]) (funext fun w' => ?_)) (by simp [jC])
    by_cases e : w' = w
    · subst e; simp [show k.1.2 w' = 1 from hk.2]
    · simp [jC, e]
  · refine ⟨_, (mem_adelicMaximalCompact.1 hk).2.1 w, (StandardMaximalCompactAdelic K n).mul_mem hk (inv_mem (mem_adelicMaximalCompact.2
      ⟨fun _ => one_mem _, fun w' => ?_, one_mem _⟩)), by simp [jC]⟩
    by_cases e : w' = w
    · subst e; simpa [jC] using (mem_adelicMaximalCompact.1 hk).2.1 w'
    · simp [jC, e]
end core
end Uf
open Uf in
theorem u6 : U6 := by
  intro K _ _ n hn π
  refine ⟨fun v => locPart π v, fun w P hP h => ?_, fun w => ?_⟩
  · obtain ⟨M, m1, m2, m3⟩ := real_standardModule_map_finiteVectors π w
    exact spanOf (jR w) m1 m2 m3 P hP h
  · obtain ⟨M, m1, m2, m3⟩ := coreC' π w
    have hC := spanOf (jC w) m1 m2 m3
    exact ⟨hC, spanTr (cj n) (fun f h => AutomorphicRepresentationsGL.Loc.smoothG_comp h fun a b => ⟨fun x => RCLike.conjCLE (x a b), by fun_prop, fun _ => rfl⟩)
      AutomorphicRepresentationsGL.Loc.conjGL_conjGL₃ (fun _ => AutomorphicRepresentationsGL.Loc.conjGL_mem_unitaryMaximalCompact) AutomorphicRepresentationsGL.Loc.exists_conjGL_expG_eq (jC w) hC⟩
end AutomorphicRepComparison
