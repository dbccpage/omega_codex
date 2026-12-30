import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight

theorem unit_maschke {G A ι : Type} [Fintype ι] [AddCommGroup A] [Module ℂ A]
    (ρ : G → Module.End ℂ A) (F : A →ₗ[ℂ] EuclideanSpace ℂ ι) (hF : Function.Injective F)
    (T : G → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (hT : ∀ g y, F (ρ g y) = T g (F y))
    (hU : ∀ g u v, inner ℂ (T g u) (T g v) = inner ℂ u v)
    (M : Submodule ℂ A) (hM : ∀ g, ∀ y ∈ M, ρ g y ∈ M) :
    ∃ P : A →ₗ[ℂ] A, (∀ y, P y ∈ M) ∧ (∀ y ∈ M, P y = y) ∧ ∀ g, P ∘ₗ ρ g = ρ g ∘ₗ P := by
  set W : Submodule ℂ (EuclideanSpace ℂ ι) := M.map F with hW
  have hWs : ∀ g, ∀ x ∈ W, T g x ∈ W := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨ρ g y, hM g y hy, hT g y⟩
  have hinj : ∀ g, Function.Injective (T g) := by
    intro g
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have := hU g u u
    rw [hu, inner_zero_left] at this
    exact inner_self_eq_zero.1 this.symm
  have hWo : ∀ g, ∀ z ∈ Wᗮ, T g z ∈ Wᗮ := by
    intro g z hz
    let Tw : W →ₗ[ℂ] W := (T g).restrict (hWs g)
    have hTi : Function.Injective Tw := by
      intro a b hab
      apply Subtype.ext
      exact hinj g (congrArg Subtype.val hab)
    have hTs : Function.Surjective Tw := LinearMap.injective_iff_surjective.1 hTi
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨w', hw'⟩ := hTs ⟨w, hw⟩
    have hw'' : T g w' = w := congrArg Subtype.val hw'
    rw [← hw'', hU]
    exact (Submodule.mem_orthogonal _ _).1 hz _ w'.2
  have hQ : ∀ g v, W.starProjection (T g v) = T g (W.starProjection v) := by
    intro g v
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hWs g _ (W.starProjection_apply_mem v)
    · intro w hw
      rw [← map_sub]
      have h1 := hWo g _ (W.sub_starProjection_mem_orthogonal v)
      have h2 := (Submodule.mem_orthogonal _ _).1 h1 w hw
      rw [inner_eq_zero_symm]; exact h2
  have hrng : ∀ v, W.starProjection v ∈ LinearMap.range F := by
    intro v
    obtain ⟨y, -, hy⟩ := W.starProjection_apply_mem v
    exact ⟨y, hy⟩
  let R := LinearEquiv.ofInjective F hF
  let P : A →ₗ[ℂ] A := R.symm.toLinearMap ∘ₗ
    ((W.starProjection : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) ∘ₗ F).codRestrict _ (fun y => hrng (F y))
  have hP : ∀ y, F (P y) = W.starProjection (F y) := by
    intro y
    have := R.apply_symm_apply ⟨W.starProjection (F y), hrng (F y)⟩
    have h2 := congrArg Subtype.val this
    simp [P, R] at h2 ⊢
  refine ⟨P, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨y0, hy0, he⟩ := W.starProjection_apply_mem (F y)
    have : P y = y0 := hF (by rw [hP, he])
    rw [this]; exact hy0
  · intro y hy
    apply hF
    rw [hP]
    exact (Submodule.starProjection_eq_self_iff).2 ⟨y, hy, rfl⟩
  · intro g
    apply LinearMap.ext; intro y
    apply hF
    simp only [LinearMap.comp_apply]
    rw [hP, hT, hQ, hT, hP]

end ArtinGaloisProofs.KTypeHighestWeight
