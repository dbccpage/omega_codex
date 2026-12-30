import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
import Mathlib.LinearAlgebra.PID
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem trace_formula_statement : KernelOperatorTraceFormula := by
  intro X Om _ κ W T R hκ hW hK hR
  have hsum : ∀ (φ : X → Om) x, (∀ y ∉ T, φ y = 0) → ∑ᶠ y, κ x y * φ y = ∑ y ∈ T, κ x y * φ y := by
    intro φ x hφ
    refine finsum_eq_sum_of_support_subset _ fun y hy => ?_
    by_contra h
    exact hy (by show κ x y * φ y = 0; rw [hφ y h, mul_zero])
  refine ⟨fun x hx => ?_, ?_⟩
  · have h1 := hW _ (hK (Pi.single x 1)) x hx
    rw [finsum_eq_single _ x (fun y hy => by rw [Pi.single_eq_of_ne hy, mul_zero])] at h1
    simpa using h1
  · let ext : (↥T → Om) →ₗ[Om] (X → Om) :=
      { toFun := fun g x => if h : x ∈ T then g ⟨x, h⟩ else 0
        map_add' := fun g g' => by funext x; by_cases h : x ∈ T <;> simp [h]
        map_smul' := fun c g => by funext x; by_cases h : x ∈ T <;> simp [h] }
    have hext0 : ∀ g, ∀ y ∉ T, ext g y = 0 := fun g y hy => by simp [ext, hy]
    have hextT : ∀ g (t : ↥T), ext g t = g t := fun g t => by simp [ext, t.2]
    let A : Matrix ↥T ↥T Om := Matrix.of fun s t => κ s t
    let f := Matrix.toLin' A
    have hfe : ∀ g, ext (f g) = fun x => ∑ᶠ y, κ x y * ext g y := by
      intro g
      funext x
      by_cases h : x ∈ T
      · show ext (f g) (⟨x, h⟩ : ↥T) = _
        rw [hextT, hsum _ _ (hext0 g), ← Finset.sum_coe_sort T]
        simp only [f, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [hextT]
      · rw [hext0 _ _ h]
        exact (hW _ (hK (ext g)) x h).symm
    let p : Submodule Om (↥T → Om) := W.comap ext
    have hf : ∀ g, f g ∈ p := fun g => by
      show ext (f g) ∈ W
      rw [hfe]
      exact hK _
    have hres : ∀ w ∈ W, ext (fun t : ↥T => w t) = w := by
      intro w hw
      funext x
      by_cases h : x ∈ T
      · exact hextT _ ⟨x, h⟩
      · rw [hext0 _ _ h, hW w hw x h]
    let e : W ≃ₗ[Om] p :=
      { toFun := fun w => ⟨fun t => w.1 t, by
          show ext _ ∈ W
          rw [hres w.1 w.2]
          exact w.2⟩
        invFun := fun g => ⟨ext g.1, g.2⟩
        map_add' := fun w w' => rfl
        map_smul' := fun c w => rfl
        left_inv := fun w => Subtype.ext (hres w.1 w.2)
        right_inv := fun g => Subtype.ext (funext fun t => hextT g.1 t) }
    have hconj : e.conj R = f.restrict (fun g _ => hf g) := by
      refine LinearMap.ext fun g => Subtype.ext (funext fun t => ?_)
      rw [LinearEquiv.conj_apply]
      show (R (e.symm g)).1 t = (f g.1) t
      rw [hR]
      show ∑ᶠ y, κ t y * ext g.1 y = _
      have := congrFun (hfe g.1) t
      rw [hextT] at this
      exact this.symm
    rw [← LinearMap.trace_conj' R e, hconj,
      LinearMap.trace_restrict_eq_of_forall_mem p f hf, Matrix.trace_toLin'_eq]
    simp only [Matrix.trace, Matrix.diag, A, Matrix.of_apply]
    exact (Finset.sum_coe_sort T fun x => κ x x).symm
