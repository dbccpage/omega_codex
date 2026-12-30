import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Generic
import Gln.AnabelianGeometry.CoveringTowers.Surface.InfiniteIndex

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
open Tower

variable {p g : ℕ} [Fact p.Prime]

variable (p g) in
theorem isProSurfaceGroup_surfaceGroup : IsProSurfaceGroup p g (SurfaceGroup p g) := by
  have word {A : Type} [Group A] (x : Fin g ⊕ Fin g → A) :
      AnabelianReciprocityLaw.surfaceWord (x ∘ .inl) (x ∘ .inr) ![] = surfaceRelator x := by
    simp [AnabelianReciprocityLaw.surfaceWord, surfaceRelator]
  refine ⟨fun N => IsProP.isPGroup_quotient (p := p) N.toSubgroup N.isOpen, _, _,
    (word _).trans (SurfaceGroup.surfaceRelator_gen p g), fun Q _ _ a b hQ h => ?_⟩
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have := IsProP.of_isPGroup hQ
  obtain ⟨f, hf⟩ : ∃ f : SurfaceGroup p g →ₜ* Q, ∀ i, f (SurfaceGroup.gen p g i) = Sum.elim a b i :=
    ⟨_, SurfaceGroup.lift_gen p _ ((word (Sum.elim a b)).symm.trans h)⟩
  refine ⟨f.toMonoidHom, ⟨(IsLocallyConstant.iff_continuous _).2 f.continuous, funext fun i => hf (.inl i),
    funext fun i => hf (.inr i)⟩, ?_⟩
  rintro φ ⟨hφ, rfl, rfl⟩
  refine congrArg (·.toMonoidHom) (SurfaceGroup.hom_ext (f := ⟨φ, hφ.continuous⟩) (f' := f) ?_)
  rintro (i | i)
  exacts [(hf (.inl i)).symm, (hf (.inr i)).symm]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P]

theorem isProSurfaceGroup_iff : IsProSurfaceGroup p g P ↔ Nonempty (P ≃ₜ* SurfaceGroup p g) :=
  ⟨fun h => Forms.IsProSurfaceGroup.nonempty_equiv (p := p) (g := g) (P := .of P) h
    (isProSurfaceGroup_surfaceGroup p g), fun ⟨e⟩ => (isProSurfaceGroup_surfaceGroup p g).of_equiv e.symm⟩

theorem exists_mul_ne_mul (hg : 2 ≤ g) (hP : IsProSurfaceGroup p g P) : ∃ x y : P, x * y ≠ y * x := by
  obtain ⟨e⟩ := isProSurfaceGroup_iff.1 hP
  by_contra! h
  have i : Fin g ⊕ Fin g := .inl ⟨0, by omega⟩
  have : SurfaceGroup.gen p g i = 1 := (SurfaceGroup.center_eq_bot hg).le <|
    Subgroup.mem_center_iff.2 fun x => e.symm.injective (by rw [map_mul, map_mul, h])
  simpa using congrArg (fun x => (SurfaceGroup.abelianize p g x).toAdd i) this

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
