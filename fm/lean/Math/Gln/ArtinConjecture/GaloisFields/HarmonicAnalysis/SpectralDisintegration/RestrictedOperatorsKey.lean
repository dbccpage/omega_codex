import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralDisintegration.BorelEmbeddingKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Complex MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.SpectralDisintegrationKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx

section hilb
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def restrictInvariant (W : Submodule ℂ E) (A : E →L[ℂ] E) (h : ∀ x ∈ W, A x ∈ W) : W →L[ℂ] W :=
  (A.comp W.subtypeL).codRestrict W (fun x => h x x.2)

theorem restrictInvariant_apply (W : Submodule ℂ E) (A : E →L[ℂ] E) (h : ∀ x ∈ W, A x ∈ W) (x : W) :
    (restrictInvariant W A h x : E) = A x := rfl

theorem restrictInvariant_sa (W : Submodule ℂ E) [CompleteSpace W] (A : E →L[ℂ] E) (h : ∀ x ∈ W, A x ∈ W)
    (hs : ∀ x ∈ W, ∀ y ∈ W, inner ℂ (A x) y = inner ℂ x (A y)) : star (restrictInvariant W A h) = restrictInvariant W A h := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, restrictInvariant_apply, restrictInvariant_apply]
  exact hs x x.2 y y.2

theorem restrictInvariant_comm (W : Submodule ℂ E) (A B : E →L[ℂ] E) (hA : ∀ x ∈ W, A x ∈ W) (hB : ∀ x ∈ W, B x ∈ W)
    (h : Commute A B) : Commute (restrictInvariant W A hA) (restrictInvariant W B hB) := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, restrictInvariant_apply]
  exact congrArg (fun f : E →L[ℂ] E => f (x : E)) h.eq

theorem restrictInvariant_norm (W : Submodule ℂ E) (A : E →L[ℂ] E) (h : ∀ x ∈ W, A x ∈ W) : ‖restrictInvariant W A h‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have := A.le_opNorm (x : E)
  rw [← restrictInvariant_apply W A h x] at this
  simpa only [Submodule.coe_norm] using this

theorem ext_closure (S : Set E) (A B : E →L[ℂ] E)
    (h : ∀ x ∈ S, ∀ y ∈ S, inner ℂ (A x) y = inner ℂ (B x) y)
    (hA : ∀ x ∈ (Submodule.span ℂ S).topologicalClosure, A x ∈ (Submodule.span ℂ S).topologicalClosure)
    (hB : ∀ x ∈ (Submodule.span ℂ S).topologicalClosure, B x ∈ (Submodule.span ℂ S).topologicalClosure) :
    ∀ x ∈ (Submodule.span ℂ S).topologicalClosure, A x = B x := by
  have h0 := adj_ext S (A - B) 0 (fun x hx y hy => by
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, h x hx y hy, sub_self, ContinuousLinearMap.zero_apply,
      inner_zero_right])
  intro x hx
  have hm : (A - B) x ∈ (Submodule.span ℂ S).topologicalClosure := by
    rw [ContinuousLinearMap.sub_apply]; exact Submodule.sub_mem _ (hA x hx) (hB x hx)
  have := h0 x hx _ hm
  rw [ContinuousLinearMap.zero_apply, inner_zero_right, inner_self_eq_zero, ContinuousLinearMap.sub_apply,
    sub_eq_zero] at this
  exact this

theorem polar_zero (S : Set E) (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ c : ℂ, x + c • y ∈ S) (D : E →L[ℂ] E)
    (h : ∀ x ∈ S, inner ℂ (D x) x = 0) : ∀ x ∈ S, ∀ y ∈ S, inner ℂ (D y) x = 0 := by
  intro x hx y hy
  have hp := inner_map_polarization (D : E →ₗ[ℂ] E) x y
  simp only [ContinuousLinearMap.coe_coe] at hp
  rw [hp]
  have e1 := h _ (hS x hx y hy 1)
  have e2 := h _ (hS x hx y hy (-1))
  have e3 := h _ (hS x hx y hy I)
  have e4 := h _ (hS x hx y hy (-I))
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  ring
end hilb

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem l2_lin (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} {v v' : RamanujanSelberg.G k r → ℂ} (hv : Z.L2 Sg v) (hv' : Z.L2 Sg v')
    (c : ℂ) : Z.L2 Sg (v + c • v') := by
  refine ⟨hv.1.add (continuous_const.smul hv'.1), fun a g => ?_, fun w hw x hx g => ?_, by exact MemLp.add hv.2.2.2 (MemLp.const_smul hv'.2.2.2 c)⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hv.2.1 a g, hv'.2.1 a g]
  · simp only [Pi.add_apply, Pi.smul_apply, hv.2.2.1 w hw x hx g, hv'.2.2.1 w hw x hx g]

theorem gen_lin (Z : Fix k r) {Sg : Finset (RamanujanSelberg.Pl k)} :
    ∀ x ∈ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u},
    ∀ y ∈ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u}, ∀ c : ℂ,
      x + c • y ∈ {f | ∃ (u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u), f = hu.2.2.2.toLp u} := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ c
  refine ⟨v + c • v', l2_lin Z hv hv' c, ?_⟩
  rw [MemLp.toLp_add hv.2.2.2 (hv'.2.2.2.const_smul c), MemLp.toLp_const_smul]

end ArtinGaloisProofs.SpectralDisintegrationKey
