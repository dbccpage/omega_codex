import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem unramifiedGaloisIsCover_of_parts (hEx2 : CurveMapExistence) (hFx : FixedFunctionDescendsInCover) (hUn : CoverPreservesUniformizers) : UnramifiedGaloisIsCover := by
  intro p k Ω _ _ _ hp hU F E _ _ _ _ ι G _ _ σ hσ hfix hunr M₀ M hM₀ hM
  have hC₀ : M₀.C.IsCurveModel := hM₀.2.1.1
  have hC : M.C.IsCurveModel := hM.2.1.1
  obtain ⟨J, hJu, hJMp, -, -, -⟩ := hEx2 p k Ω hp hU M₀.C M.C hC₀ hC M₀.C.g M.C.g F E hM₀.1 hM.1
    M₀.j M₀.e M.j M.e hM₀.2.2 hM.2.2 ι
  have hJc : ∀ y : F, J (M₀.j y) = M.j (ι y) := fun y =>
    RingHom.congr_fun ((hJu J).mpr rfl) y
  have hR : ∀ g : G, ∃ R : M.C.F →ₐ[Ω] M.C.F,
      (∀ R' : M.C.F →ₐ[Ω] M.C.F, (R' : M.C.F →+* M.C.F).comp M.j = M.j.comp ((σ g : E ≃ₐ[k] E).toAlgHom : E →+* E) ↔ R' = R) ∧
      Function.Bijective R := by
    intro g
    obtain ⟨R, hRu, -, -, -, hRb⟩ := hEx2 p k Ω hp hU M.C M.C hC hC M.C.g M.C.g E E hM.1 hM.1
      M.j M.e M.j M.e hM.2.2 hM.2.2 (σ g).toAlgHom
    exact ⟨R, hRu, hRb (σ g).bijective⟩
  choose R hRu hRb using hR
  have hRc : ∀ (g : G) (x : E), R g (M.j x) = M.j (σ g x) := fun g x =>
    RingHom.congr_fun ((hRu g (R g)).mpr rfl) x
  have hR1 : R 1 = AlgHom.id Ω M.C.F := by
    refine ((hRu 1 _).mp ?_).symm
    ext x; simp
  have hRm : ∀ g h : G, R (g * h) = (R g).comp (R h) := by
    intro g h
    refine ((hRu (g * h) _).mp ?_).symm
    ext x
    simp [hRc, map_mul, AlgEquiv.mul_apply]
  let ρ : G →* (M.C.F ≃ₐ[Ω] M.C.F) :=
    { toFun := fun g => AlgEquiv.ofBijective (R g) (hRb g)
      map_one' := by
        ext x
        simp [hR1]
      map_mul' := by
        intro g h
        ext x
        simp [hRm, AlgEquiv.mul_apply] }
  have hρc : ∀ (g : G) (x : E), ρ g (M.j x) = M.j (σ g x) := fun g x => hRc g x
  have hρa : ∀ (g : G) (f : M.C.F), ρ g f = R g f := fun g f => rfl
  refine ⟨J, ρ, ⟨hJMp, ?_, ?_, ?_, ?_⟩, hJc, hρc⟩
  · exact hUn p k Ω hp hU F E ι G σ hσ hfix hunr M₀ M hM₀ hM J hJMp hJc
  · intro g h hgh
    have h1 : σ g = σ h := by
      ext x
      apply (M.j).injective
      rw [← hρc, ← hρc, hgh]
    exact hσ h1
  · intro g f
    rw [hM.2.2.2.2.1]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨σ g x, (hρc g x).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨σ g⁻¹ x, ?_⟩
      rw [← hρc, hx, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]
  · intro x
    constructor
    · rintro ⟨y, rfl⟩ g
      have h2 : ((ρ g).toAlgHom.comp J) = J := by
        apply (hJu _).mp
        ext z
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_comp,
          AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom]
        rw [hJc, hρc, ((hfix (ι z)).mpr ⟨z, rfl⟩) g]
      exact congrArg (fun φ : M₀.C.F →ₐ[Ω] M.C.F => φ y) h2
    · exact hFx p k Ω hp hU F E ι G σ hσ hfix hunr M₀ M hM₀ hM J hJMp hJc ρ hρc x

end PadicSections.G.Mv
