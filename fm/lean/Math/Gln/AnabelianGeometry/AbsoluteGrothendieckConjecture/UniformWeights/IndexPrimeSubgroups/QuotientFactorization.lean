import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section

section
variable {F Γ : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [Group Γ] [TopologicalSpace Γ] [T2Space Γ]

theorem isQuotientMap_of_Quo {V N : Subgroup F} {π : V →* Γ} (hV : IsOpen (V : Set F)) (hQ : Quo V N π) :
    Topology.IsQuotientMap π := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen V hV).isCompact
  exact IsClosedMap.isQuotientMap hQ.1.isClosedMap hQ.1 hQ.2.1

theorem co_fib {V N : Subgroup F} {π : V →* Γ} (hQ : Quo V N π) {v v' : V} (h : π v = π v') :
    ((v⁻¹ * v' : V) : F) ∈ N := by
  rw [← hQ.2.2]; rw [map_mul, map_inv, h, inv_mul_cancel]

theorem co_fac_fun {X : Type} {V N : Subgroup F} {π : V →* Γ} (hV : IsOpen (V : Set F)) (hQ : Quo V N π)
    (f : V → X) (hf : IsLocallyConstant f) (exists_place_above₆ : ∀ v v' : V, π v = π v' → f v = f v') :
    ∃ f' : Γ → X, IsLocallyConstant f' ∧ ∀ v : V, f' (π v) = f v := by
  classical
  let f' : Γ → X := fun γ => f (Classical.choose (hQ.2.1 γ))
  have hf' : ∀ v : V, f' (π v) = f v := fun v => exists_place_above₆ _ _ (Classical.choose_spec (hQ.2.1 (π v)))
  refine ⟨f', ?_, hf'⟩
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro x
  rw [← (isQuotientMap_of_Quo hV hQ).isOpen_preimage]
  have : π ⁻¹' (f' ⁻¹' {x}) = f ⁻¹' {x} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, hf']
  rw [this]; exact hf.isOpen_fiber x

theorem co_fac {P : Type} [Group P] {V N : Subgroup F} {π : V →* Γ} (hV : IsOpen (V : Set F)) (hQ : Quo V N π)
    (h : V →* P) (hh : IsLocallyConstant h) (hN : ∀ v : V, (v : F) ∈ N → h v = 1) :
    ∃ t : (⊤ : Subgroup Γ) →* P, IsLocallyConstant t ∧ ∀ v : V, t ⟨π v, trivial⟩ = h v := by
  have exists_place_above₆ : ∀ v v' : V, π v = π v' → h v = h v' := by
    intro v v' hvv
    have := hN _ (co_fib hQ hvv)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  obtain ⟨f', hf'l, hf'⟩ := co_fac_fun hV hQ h hh exists_place_above₆
  have hmul : ∀ x y : (⊤ : Subgroup Γ), f' ((x * y : (⊤ : Subgroup Γ)) : Γ) = f' x * f' y := by
    intro x y
    obtain ⟨v, hv⟩ := hQ.2.1 x
    obtain ⟨w, hw⟩ := hQ.2.1 y
    have : ((x * y : (⊤ : Subgroup Γ)) : Γ) = π (v * w) := by rw [map_mul, hv, hw]; rfl
    rw [this, hf', ← hv, ← hw, hf', hf', map_mul]
  refine ⟨{ toFun := fun x => f' x, map_one' := ?_, map_mul' := hmul }, ?_, fun v => hf' v⟩
  · have : ((1 : (⊤ : Subgroup Γ)) : Γ) = π 1 := by rw [map_one]; rfl
    show f' _ = 1
    rw [this, hf', map_one]
  · exact hf'l.comp_continuous continuous_subtype_val

end

end
end AbsoluteGrothendieck.UniformWeights.Core
