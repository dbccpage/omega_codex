import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements

noncomputable section

open Classical

namespace PadicSections.G.AutomorphismRestriction

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem rs (hMp0 : FunctionFieldMapProperties) : PadicSections.G.ModelStatements.AutomorphismRestriction₂ := by
  intro p k Ω _ _ _ hp hU C₂ C' j hC₂ hC' hMp γ₁ hγ₁ hst
  obtain ⟨-, -, hFL1, hFL2, -⟩ := hMp0 p k k Ω hp hU C₂ C' hC₂ hC' j hMp
  have hFL : ∀ f, f ∈ C₂.FunctionSubfieldOver (k0 k k Ω) ↔ j f ∈ C'.FunctionSubfieldOver (k0 k k Ω) :=
    fun f => ⟨fun h => hFL2 _ le_rfl f h, fun h => hFL1 f h⟩
  have hinj : Function.Injective j := (j : C₂.F →+* C'.F).injective
  have hmem : ∀ f, γ₁ (j f) ∈ j.range := fun f => by
    have := (hst (j f)).2 ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := this; exact ⟨g, hg⟩
  let e := AlgEquiv.ofInjective j hinj
  have he : ∀ z : j.range, j (e.symm z) = z := fun z => by
    have h := AlgEquiv.ofInjective_apply j hinj (e.symm z)
    rw [← h]; exact congrArg Subtype.val (e.apply_symm_apply z)
  let ψ : C₂.F →ₐ[Ω] C₂.F := e.symm.toAlgHom.comp ((γ₁.toAlgHom.comp j).codRestrict j.range hmem)
  have hψ : ∀ f, j (ψ f) = γ₁ (j f) := fun f => he _
  have hsurj : Function.Surjective ψ := by
    intro f
    have h1 : γ₁ (γ₁.symm (j f)) ∈ (j : C₂.F →+* C'.F).range := by
      rw [AlgEquiv.apply_symm_apply]; exact ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := (hst _).1 h1
    refine ⟨g, hinj ?_⟩
    rw [hψ]; change γ₁ (j g) = j f
    rw [show j g = γ₁.symm (j f) from hg, AlgEquiv.apply_symm_apply]
  have hbij : Function.Bijective ψ := ⟨(ψ : C₂.F →+* C₂.F).injective, hsurj⟩
  set γ' := AlgEquiv.ofBijective ψ hbij with hγ'
  have hγj : ∀ f, j (γ' f) = γ₁ (j f) := hψ
  have hγji : ∀ f, j (γ'.symm f) = γ₁.symm (j f) := fun f => by
    have := hγj (γ'.symm f)
    rw [AlgEquiv.apply_symm_apply] at this
    rw [this, AlgEquiv.symm_apply_apply]
  refine ⟨γ', fun f => ?_, hγj, fun W => ?_⟩
  · rw [hFL, hFL, hγj]; exact hγ₁ (j f)
  · apply Subtype.ext
    obtain ⟨-, hund, -⟩ := hMp0 p k k Ω hp hU C₂ C' hC₂ hC' j hMp
    rw [hund]
    show (W.1.comap (ka γ₁).σ.symm.toRingHom).comap (j : C₂.F →+* C'.F) =
      (und j W).1.comap (ka γ').σ.symm.toRingHom
    rw [hund]
    ext x
    simp only [ValuationSubring.mem_comap]
    show γ₁.symm (j x) ∈ W.1 ↔ j (γ'.symm x) ∈ W.1
    rw [hγji]

end PadicSections.G.AutomorphismRestriction
