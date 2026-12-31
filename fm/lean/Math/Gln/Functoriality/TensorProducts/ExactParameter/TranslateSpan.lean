import Gln.Functoriality.TensorProducts.ExactParameter.CapelliEigenproperty
import Gln.Functoriality.TensorProducts.ExactParameter.PureTensors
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
open AutomorphicRepComparison.ScalarSubquotient (Stab Line)
open RamanujanSelberg (GK GLFin capelli SmoothAt cj Pl)
open FontaineMazurTheory.E0
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {Pf : LocalFunctionSpaces S N}
  {P : RP K → Submodule ℂ (GL (Fin N) ℝ → ℂ)} {Q : CP K → Submodule ℂ (GL (Fin N) ℂ → ℂ)}
  {B : (ArchimedeanGL₃ K N → ℂ) →ₗ[ℂ] (GLFiniteAdeles K N → ℂ) →ₗ[ℂ] Fa K N}
variable (Pf P Q B) in
def gens : Set (Fa K N) := {φ | ∃ h : GLFiniteAdeles K N, ∃ F ∈ ArchimedeanTensorSubmodule P Q, ∃ ξ ∈ Pif Pf, φ = rt ((1, h) : GK K N) (B F ξ)}
variable (Pf P Q B) in
def TranslateSpan₃ : Submodule ℂ (Fa K N) := Submodule.span ℂ (gens Pf P Q B)
theorem atI_of_imp {n : ℕ} {P₁ P₂ R : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop} (h₁ : AtI P₁) (h₂ : AtI P₂)
    (f : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n), P₁ 𝕜 j → P₂ 𝕜 j → R 𝕜 j) : AtI R :=
  ⟨fun w => f _ _ (h₁.1 w) (h₂.1 w), fun w => ⟨f _ _ (h₁.2 w).1 (h₂.2 w).1, f _ _ (h₁.2 w).2 (h₂.2 w).2⟩⟩
theorem gd : AtI (K := K) (n := N) fun _ _ j => AutomorphicRepComparison.CapelliOperators.Good j :=
  ⟨fun w => AutomorphicRepComparison.CapelliOperators.good_R w, fun w => ⟨AutomorphicRepComparison.CapelliOperators.good_C w, AutomorphicRepComparison.CapelliOperators.good_D w⟩⟩
theorem pre_V (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) : ∀ φ ∈ TranslateSpan₃ Pf P Q B, Pre φ :=
  pre_span fun φ ⟨h, F, hF, ξ, hξ, e⟩ => e ▸ pre_rightTranslate_finite h (hS.pre F hF ξ hξ)
theorem stab_span {O : Set (Fa K N → Fa K N)} {s : Set (Fa K N)} (L : Line O (Submodule.span ℂ s))
    (h : ∀ A ∈ O, ∀ φ ∈ s, A φ ∈ Submodule.span ℂ s) : Stab O (Submodule.span ℂ s) := fun φ hφ A hA => by
  induction hφ using Submodule.span_induction with
  | mem x hx => exact h A hA x hx
  | zero =>
    have := (L A hA).2 0 0
    rw [zero_smul, zero_smul] at this
    rw [this]; exact zero_mem _
  | add x y hx hy a b => rw [(L A hA).1 x hx y hy]; exact add_mem a b
  | smul c x hx a => rw [(L A hA).2 c x]; exact Submodule.smul_mem _ c a
theorem c1 (h : GLFiniteAdeles K N) (k : ArchimedeanGL₃ K N) : ((k, 1) : GK K N) * (1, h) = (1, h) * (k, 1) := Prod.ext (by simp) (by simp)
theorem lie_gen (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) {𝕜 : Type} [RCLike 𝕜] {j : GLFin N 𝕜 →* GK K N} (g : AutomorphicRepComparison.CapelliOperators.Good j)
    (l : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, ∀ ξ ∈ Pif Pf, B (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F) ξ = lieDerivativeAlong j X (B F ξ))
    (m : ∀ X, ∀ F ∈ ArchimedeanTensorSubmodule P Q, lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F ∈ ArchimedeanTensorSubmodule P Q ∧ ∀ g, HasDerivAt
      (fun t : ℝ => F (g * ((MonoidHom.fst _ _).comp j) (matrixExpGL X t))) (lieDerivativeAlong ((MonoidHom.fst _ _).comp j) X F g) 0)
    (h : GLFiniteAdeles K N) {F} (hF : F ∈ ArchimedeanTensorSubmodule P Q) {ξ} (hξ : ξ ∈ Pif Pf) (X) :
    lieDerivativeAlong j X (rt ((1, h) : GK K N) (B F ξ)) ∈ TranslateSpan₃ Pf P Q B := by
  rw [InducedModule.TypeSpaceFiniteDim.lieDeriv_translate_of_commute j X (fun a => AutomorphicRepComparison.LocalComponent.comm_12 (g.ctr a) rfl), ← l X F hF ξ hξ]
  exact Submodule.subset_span ⟨h, _, (m X F hF).1, ξ, hξ, rfl⟩
theorem stable_translateSpan (hS : FontaineMazurTheory.Slots S (ArchimedeanTensorSubmodule P Q) Pf B) (hP : ∀ w, IsGK (P w)) (hQ : ∀ w, IsGK (Q w)) : IsAdelicLieCompactSubmodule (TranslateSpan₃ Pf P Q B) := by
  refine AutomorphicRepComparison.ScalarSubquotient.isAdelicLieCompactSubmodule_iff_stable.2 (stab_span (AutomorphicRepComparison.ScalarSubquotient.line_ops fun φ hφ => (pre_V hS φ hφ).sm) fun A hA φ hφ => ?_)
  obtain ⟨h, F, hF, ξ, hξ, rfl⟩ := hφ
  refine (AutomorphicRepComparison.ScalarSubquotient.ops_iff (fun A => A (rt ((1, h) : GK K N) (B F ξ)) ∈ TranslateSpan₃ Pf P Q B)).2 ⟨?_, fun k hk => ?_, fun h' => ?_⟩ A hA
  · exact ⟨fun w => lie_gen hS (gd.1 w) (hS.lie.1 w) ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).1 w) h hF hξ, fun w =>
      ⟨lie_gen hS (gd.2 w).1 (hS.lie.2 w).1 ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).2 w).1 h hF hξ,
        lie_gen hS (gd.2 w).2 (hS.lie.2 w).2 ((archimedeanTensorSubmodule_lieDeriv_stable hP hQ).2 w).2 h hF hξ⟩⟩
  · rw [InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, c1, ← InducedModule.SphericalLine₃.rt_rt_eq_rt_mul, ← hS.kk F hF ξ hξ k hk]
    exact Submodule.subset_span ⟨h, _, rightTranslate_mem_archimedeanTensorSubmodule hP hQ hk hF, ξ, hξ, rfl⟩
  · rw [InducedModule.SphericalLine₃.rt_rt_eq_rt_mul]
    exact Submodule.subset_span ⟨h' * h, F, hF, ξ, hξ, by congr 1; exact Prod.ext (by simp) rfl⟩
theorem all_in {U : Submodule ℂ (Fa K N)} (hU : IsAdelicLieCompactSubmodule U)
    (h : ∀ f f' x, (∀ w, f w ∈ P w) → (∀ w, f' w ∈ Q w) → UnitaryConverseTheorem.Pure Pf x → B (archimedeanPureTensor f f') (UnitaryConverseTheorem.productOutside x) ∈ U) :
    TranslateSpan₃ Pf P Q B ≤ U := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h', F, hF, ξ, hξ, rfl⟩
  refine InducedModule.SphericalLine₃.rt_mem_of_stb_of_fst_eq_one hU rfl ?_
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨f, f', a, b, rfl⟩ := hF
    exact UnitaryConverseTheorem.Pif_ind (p := fun ξ => B (archimedeanPureTensor f f') ξ ∈ U) (fun x hx => h f f' x a b hx) (by simp)
      (fun x _ y _ p q => by rw [map_add]; exact add_mem p q) (fun c x _ p => by rw [map_smul]; exact U.smul_mem c p) hξ
  | zero => simp
  | add x y _ _ p q => rw [map_add, LinearMap.add_apply]; exact add_mem p q
  | smul c x _ p => rw [map_smul, LinearMap.smul_apply]; exact U.smul_mem c p
end FontaineMazurTheory.Q
