import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace SplitExactTrace

variable {R : Type} [CommRing R]

theorem trace_block {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (φ : (M × N) →ₗ[R] (M × N)) :
    LinearMap.trace R (M × N) φ =
      LinearMap.trace R M (LinearMap.fst R M N ∘ₗ φ ∘ₗ LinearMap.inl R M N) +
      LinearMap.trace R N (LinearMap.snd R M N ∘ₗ φ ∘ₗ LinearMap.inr R M N) := by
  have h : φ = LinearMap.inl R M N ∘ₗ (LinearMap.fst R M N ∘ₗ φ) +
      LinearMap.inr R M N ∘ₗ (LinearMap.snd R M N ∘ₗ φ) := by
    refine LinearMap.ext fun x => ?_
    ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, ← LinearMap.trace_comp_comm' (LinearMap.inl R M N),
    ← LinearMap.trace_comp_comm' (LinearMap.inr R M N)]
  simp only [LinearMap.comp_assoc]

theorem trace_add_of_shortExact {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₃] [Module.Finite R M₃]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : ∀ y, g y = 0 ↔ ∃ x, f x = y)
    (φ₁ : M₁ →ₗ[R] M₁) (φ₂ : M₂ →ₗ[R] M₂) (φ₃ : M₃ →ₗ[R] M₃)
    (h₁ : ∀ x, φ₂ (f x) = f (φ₁ x)) (h₃ : ∀ y, g (φ₂ y) = φ₃ (g y)) :
    Module.Free R M₂ ∧ Module.Finite R M₂ ∧
      LinearMap.trace R M₂ φ₂ = LinearMap.trace R M₁ φ₁ + LinearMap.trace R M₃ φ₃ := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have hs' : ∀ b, g (s b) = b := fun b => LinearMap.congr_fun hs b
  have hgf : ∀ a, g (f a) = 0 := fun a => (hex _).2 ⟨a, rfl⟩
  let e : (M₁ × M₃) →ₗ[R] M₂ := f.coprod s
  have he : Function.Bijective e := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨a, b⟩ h
      simp only [e, LinearMap.coprod_apply] at h
      have hb : b = 0 := by
        have := congrArg g h
        rwa [map_add, hgf, hs', zero_add, map_zero] at this
      subst hb
      rw [map_zero, add_zero] at h
      have ha : a = 0 := hf (by rw [h, map_zero])
      simp [ha]
    · intro y
      obtain ⟨a, ha⟩ := (hex (y - s (g y))).1 (by rw [map_sub, hs', sub_self])
      exact ⟨(a, g y), by simp [e, ha]⟩
  let E : (M₁ × M₃) ≃ₗ[R] M₂ := LinearEquiv.ofBijective e he
  have hE1 : ∀ a, E.symm (f a) = (a, 0) := fun a => by
    apply E.injective; simp [E, e]
  have key : ∀ p : M₁ × M₃, g (E p) = p.2 := fun p => by
    simp [E, e, LinearEquiv.ofBijective_apply, hgf, hs']
  have hE2 : ∀ y, (E.symm y).2 = g y := fun y => by
    rw [← key (E.symm y), E.apply_symm_apply]
  have : Module.Free R M₂ := Module.Free.of_equiv E
  have : Module.Finite R M₂ := Module.Finite.equiv E
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← LinearMap.trace_conj' φ₂ E.symm, trace_block]
  congr 1
  · congr 1
    ext x
    simp [LinearEquiv.conj_apply, E, e, h₁, hE1]
  · congr 1
    ext b
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.inr_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm]
    rw [hE2, h₃]
    congr 1
    simp [E, e, hs']

end SplitExactTrace
end G
end PadicSections
