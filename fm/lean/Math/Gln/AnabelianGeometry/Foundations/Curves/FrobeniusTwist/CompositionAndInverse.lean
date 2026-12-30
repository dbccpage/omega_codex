import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.TwistComposition

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem tw_comp {p i i' : ℕ} {C C₁ C₂ : Cv k Ω} {J : C.F →ₐ[Ω] C₁.F} {J' : C₁.F →ₐ[Ω] C₂.F}
    (h : IsFrobeniusTwistMap k p i C C₁ J) (h' : IsFrobeniusTwistMap k p i' C₁ C₂ J') : IsFrobeniusTwistMap k p (i + i') C C₂ (J'.comp J) := by
  obtain ⟨hm, hr⟩ := h
  obtain ⟨hm', hr'⟩ := h'
  refine ⟨fun σ hσ f => ?_, fun x => ?_⟩
  · show J' (J _) = _
    rw [hm σ hσ f, hm' σ hσ (J f)]; rfl
  · constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨y₁, hy₁⟩ := (hr (J f)).1 ((AlgHom.mem_range J).2 ⟨f, rfl⟩)
      obtain ⟨y₂, hy₂⟩ := (hr' (J' y₁)).1 ((AlgHom.mem_range J').2 ⟨y₁, rfl⟩)
      refine ⟨y₂, ?_⟩
      show J' (J f) = _
      rw [hy₁, map_pow, hy₂, ← pow_mul, pow_add, mul_comm]
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := (AlgHom.mem_range J').1 ((hr' (y ^ p ^ i')).2 ⟨y, rfl⟩)
      obtain ⟨f, hf⟩ := (AlgHom.mem_range J).1 ((hr (z ^ p ^ i)).2 ⟨z, rfl⟩)
      refine (AlgHom.mem_range _).2 ⟨f, ?_⟩
      show J' (J f) = _
      rw [hf, map_pow, hz, ← pow_mul, pow_add, mul_comm]

theorem exists_inverse_frobeniusTwist_zero {p : ℕ} {C C' : Cv k Ω} {θ : C.F →ₐ[Ω] C'.F} (h : IsFrobeniusTwistMap k p 0 C C' θ) :
    ∃ θ' : C'.F →ₐ[Ω] C.F, IsFrobeniusTwistMap k p 0 C' C θ' := by
  obtain ⟨hm, hr⟩ := h
  have hinj : Function.Injective θ := (θ : C.F →+* C'.F).injective
  have hsurj : Function.Surjective θ := fun x =>
    (AlgHom.mem_range θ).1 ((hr x).2 ⟨x, by simp⟩)
  let e := AlgEquiv.ofBijective θ ⟨hinj, hsurj⟩
  refine ⟨e.symm.toAlgHom, fun σ hσ f => ?_, fun x => ⟨fun _ => ⟨x, by simp⟩, fun _ =>
    (AlgHom.mem_range _).2 ⟨θ x, e.symm_apply_apply x⟩⟩⟩
  apply hinj
  have h1 : θ (e.symm f) = f := e.apply_symm_apply f
  have h2 : θ (e.symm ((C'.lift σ).σ f)) = (C'.lift σ).σ f := e.apply_symm_apply _
  show θ (e.symm _) = θ _
  rw [h2, hm σ hσ]
  exact congrArg (C'.lift σ).σ h1.symm

end PadicSections.G.TwistComposition
