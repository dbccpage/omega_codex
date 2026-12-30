import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCover.DegreeBound

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties Module

theorem fixedFunctionDescendsInCover_of : FixedFunctionDescendsInCover := by
  intro p k Ω _ _ _ hp hU F E _ _ _ _ ι G _ _ σ hσ hfix hunr M₀ M hM₀ hM j hjMp hjc ρ hρc x hx
  have hgen₀ : ∀ y : M₀.C.F, y ∈ Subfield.closure ((M₀.C.F₀ : Set M₀.C.F) ∪
      algebraMap Ω M₀.C.F '' ((⊤ : IntermediateField k Ω) : Set Ω)) := by
    intro y
    have h := hM₀.2.1.1.2.2.2.2.1
    have : y ∈ M₀.C.FunctionSubfieldOver ⊤ := by rw [h]; trivial
    exact this
  have hF₀ : (M₀.C.F₀ : Set M₀.C.F) ⊆ Set.range M₀.j := by
    intro y hy
    have : y ∈ M₀.C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hy)
    rw [hM₀.2.2.2.2.1] at this
    exact this
  have hfj : ∀ (g : G) (y : M₀.C.F), ρ g (j y) = j y := by
    intro g y
    let φ₁ : M₀.C.F →+* M.C.F := ((ρ g : M.C.F ≃ₐ[Ω] M.C.F) : M.C.F →+* M.C.F).comp (j : M₀.C.F →+* M.C.F)
    let φ₂ : M₀.C.F →+* M.C.F := (j : M₀.C.F →+* M.C.F)
    have hle : Subfield.closure ((M₀.C.F₀ : Set M₀.C.F) ∪
        algebraMap Ω M₀.C.F '' ((⊤ : IntermediateField k Ω) : Set Ω)) ≤ φ₁.eqLocusField φ₂ := by
      rw [Subfield.closure_le]
      rintro z (hz | ⟨c, -, rfl⟩)
      · obtain ⟨w, rfl⟩ := hF₀ hz
        show ρ g (j (M₀.j w)) = j (M₀.j w)
        rw [hjc, hρc, ((hfix (ι w)).mpr ⟨w, rfl⟩) g]
      · show ρ g (j (algebraMap Ω M₀.C.F c)) = j (algebraMap Ω M₀.C.F c)
        rw [AlgHom.commutes, AlgEquiv.commutes]
    exact hle (hgen₀ y)
  obtain ⟨n, b, hn, hb⟩ := exists_spanning_family_card_le_of_fixed ι σ hfix
  letI : Algebra M₀.C.F M.C.F := (j : M₀.C.F →+* M.C.F).toAlgebra
  have halg : ∀ a : M₀.C.F, algebraMap M₀.C.F M.C.F a = j a := fun a => rfl
  set v : Fin n → M.C.F := fun i => M.j (b i) with hv
  have hTs : ∀ e : E, M.j e ∈ Submodule.span M₀.C.F (Set.range v) := by
    intro e
    obtain ⟨c, hc⟩ := hb e
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul, ← hjc, ← halg, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨hfin, hdim⟩ := finiteDimensional_finrank_le_of_closure v (Set.range M.j)
    (by rintro _ ⟨e, rfl⟩; exact hTs e)
    (fun i k => by
      have : v i * v k = M.j (b i * b k) := by rw [hv, map_mul]
      rw [this]; exact hTs _)
    (by rw [← map_one M.j]; exact hTs 1)
    (by
      intro y
      have h := hM.2.1.1.2.2.2.2.1
      have hy : y ∈ M.C.FunctionSubfieldOver ⊤ := by rw [h]; trivial
      refine Subfield.closure_mono ?_ hy
      rintro z (hz | ⟨c, -, rfl⟩)
      · right
        have : z ∈ M.C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hz)
        rw [hM.2.2.2.2.1] at this
        exact this
      · left
        exact ⟨algebraMap Ω M₀.C.F c, by rw [halg, AlgHom.commutes]⟩)
  let ρA : G →* (M.C.F ≃ₐ[M₀.C.F] M.C.F) :=
    { toFun := fun g => { (ρ g).toRingEquiv with commutes' := fun a => hfj g a }
      map_one' := AlgEquiv.ext fun z => by
        show ρ 1 z = z
        rw [map_one]; rfl
      map_mul' := fun g h => AlgEquiv.ext fun z => by
        show ρ (g * h) z = ρ g (ρ h z)
        rw [map_mul]; rfl }
  have hρA : ∀ g z, ρA g z = ρ g z := fun g z => rfl
  have hinj : Function.Injective ρA := by
    intro g h hgh
    apply hσ
    ext e
    have h1 := congrArg (fun φ : M.C.F ≃ₐ[M₀.C.F] M.C.F => φ (M.j e)) hgh
    simp only [hρA, hρc] at h1
    exact M.j.injective h1
  obtain ⟨a, ha⟩ := mem_range_algebraMap_of_fixed_of_finrank_le ρA hinj (hdim.trans hn) x (fun g => by rw [hρA]; exact hx g)
  exact ⟨a, ha⟩

end PadicSections.G.Mv
