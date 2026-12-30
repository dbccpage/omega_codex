import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights Matrix Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem crossedHom_apply_one {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F}
    {ψ : V →* ℂ_[p]ˣ} {φ : V → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p V ψ) : φ 1 = 0 := by
  have h := hφ.2 1 1
  simpa using h

theorem coe_comapProjection {Ph F : Type} [Group Ph] [Group F] (pr : Ph →* F) (V : Subgroup F)
    (x : V.comap pr) : ((comapProjection pr V x : V) : F) = pr (x : Ph) := rfl

theorem comapProjection_surjective {Ph F : Type} [Group Ph] [Group F] (pr : Ph →* F)
    (hpr : Function.Surjective pr) (V : Subgroup F) : Function.Surjective (comapProjection pr V) := by
  intro v
  obtain ⟨x, hx⟩ := hpr (v : F)
  have hxV : x ∈ V.comap pr := by
    show pr x ∈ V
    rw [hx]
    exact v.2
  exact ⟨⟨x, hxV⟩, Subtype.ext hx⟩

theorem twistedEquivarianceDefect_comp_comapProjection {H0 : Subgroup (padicInertiaSubgroup p)} {F Ph : Type} [Group F] [Group Ph]
    (ρ : H0 →* MulAut F) (ρt : H0 →* MulAut Ph) (pr : Ph →* F)
    (hc : ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v)) (V : Subgroup F) (σ : H0) (k : ℤ)
    (φ : V → ℂ_[p]) :
    twistedEquivarianceDefect p ρt (V.comap pr) σ k (φ ∘ comapProjection pr V) = twistedEquivarianceDefect p ρ V σ k φ ∘ comapProjection pr V := by
  classical
  funext v
  simp only [twistedEquivarianceDefect, Function.comp_apply]
  split_ifs with h1 h2 h2
  · rw [show comapProjection pr V ⟨ρt σ (v : Ph), h1⟩ = ⟨ρ σ ((comapProjection pr V v : V) : F), h2⟩ from
      Subtype.ext (hc σ (v : Ph))]
  · exfalso
    apply h2
    have h3 : pr (ρt σ (v : Ph)) ∈ V := h1
    rw [hc] at h3
    exact h3
  · exfalso
    apply h1
    show pr (ρt σ (v : Ph)) ∈ V
    rw [hc]
    exact h2
  · rfl

theorem coboundary_comp_comapProjection_mem {F Ph : Type} [Group F] [Group Ph] [TopologicalSpace F] [TopologicalSpace Ph]
    (pr : Ph →* F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) {f : V → ℂ_[p]}
    (hf : f ∈ coboundarySubmodule p V ψ) :
    f ∘ comapProjection pr V ∈ coboundarySubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hf
  refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
  rw [← hc]
  rfl

theorem preservesSubgroupChar_of_comap {H0 : Subgroup (padicInertiaSubgroup p)} {F Ph : Type} [Group F] [Group Ph]
    [TopologicalSpace F] [TopologicalSpace Ph]
    (ρ : H0 →* MulAut F) (ρt : H0 →* MulAut Ph) (pr : Ph →* F)
    (hsurj : Function.Surjective pr) (hc : ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v))
    (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) (Hz : Subgroup (padicInertiaSubgroup p))
    (hK : PreservesSubgroupChar p ρt Hz (V.comap pr) (ψ.comp (comapProjection pr V))) :
    PreservesSubgroupChar p ρ Hz V ψ := by
  refine ⟨fun σ hσ u => ?_, fun σ hσ v h => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj u
    have h1 := hK.1 σ hσ x
    simp only [Subgroup.mem_comap, hc] at h1
    exact h1
  · obtain ⟨x, rfl⟩ := comapProjection_surjective pr hsurj V v
    have h' : ρt σ (x : Ph) ∈ V.comap pr := by
      show pr (ρt σ (x : Ph)) ∈ V
      rw [hc]
      exact h
    have he : (⟨ρ σ ((comapProjection pr V x : V) : F), h⟩ : V) = comapProjection pr V ⟨ρt σ (x : Ph), h'⟩ :=
      Subtype.ext (hc σ (x : Ph)).symm
    rw [he]
    exact hK.2 σ hσ x h'

theorem trace_aeval_transpose {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (f : K[X]) : Matrix.trace (aeval Mᵀ f) = Matrix.trace (aeval M f) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_smul, ← Matrix.transpose_pow, Matrix.trace_transpose]

theorem trace_rows {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (f : K[X]) : Matrix.trace (aeval M f) =
      LinearMap.trace K (Fin d → K) (aeval (Matrix.toLinAlgEquiv' Mᵀ) f) := by
  rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply]
  change _ = LinearMap.trace K (Fin d → K) (Matrix.toLin' (aeval Mᵀ f))
  rw [Matrix.trace_toLin'_eq, trace_aeval_transpose]

theorem toLinAlgEquiv_transpose_apply {K : Type} [Field K] {d : ℕ} (M : Matrix (Fin d) (Fin d) K)
    (v : Fin d → K) : Matrix.toLinAlgEquiv' Mᵀ v = v ᵥ* M := by
  rw [show Matrix.toLinAlgEquiv' Mᵀ v = Matrix.toLin' Mᵀ v from rfl, Matrix.toLin'_apply,
    Matrix.mulVec_transpose]

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
