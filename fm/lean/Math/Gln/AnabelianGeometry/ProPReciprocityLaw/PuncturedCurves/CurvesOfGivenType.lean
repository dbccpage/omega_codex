import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Examples
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.SmoothCase.GeometricallyProPModels
import Gln.AnabelianGeometry.ProPReciprocityLaw.PuncturedCurves.MaximalProPQuotient

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open Function
open Descent (forall_pQuotient_iff)
open AnabelianReciprocityLaw (Extension FieldCurve)

variable {p g n : ℕ} {K : Type} [Field K] {X : Extension K}

theorem exists_presentation (h : HasProType p X g n) :
    ∃ (a b : Fin g → X.Δ) (c : Fin n → X.Δ), IsProSurfacePresentation p a b c ∧ X.inertiaSets = ProPGrothendieck.MarkedSurfaceGroups.MarkInertiaGroups c := by
  obtain ⟨a, b, c, hp, hc⟩ := h
  refine ⟨a, b, c, hp, congrArg (insert _) ?_⟩
  have key (z : X.Δ) : {x : X.Δ | (x : X.E) ∈ (Subgroup.zpowers (z : X.E)).topologicalClosure} = AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc z := by
    ext x
    change (x : X.E) ∈ closure (Subgroup.zpowers (X.Δ.subtype z) : Set X.E) ↔ x ∈ closure _
    rw [← MonoidHom.map_zpowers]
    exact closure_subtype.symm
  ext S
  rw [hc]
  constructor
  · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
    exact ⟨i, d, key _⟩
  · rintro ⟨i, d, rfl⟩
    exact ⟨_, ⟨i, d, rfl⟩, (key _).symm⟩

theorem image_inertiaSets {G P : Type} [Group G] [TopologicalSpace G] [ProPGrothendieck.MeasureValuedCocycles.Pf G] [Group P] [TopologicalSpace P]
    [ProPGrothendieck.MeasureValuedCocycles.Pf P] {r : G →ₜ* P} (onto : Surjective r) (c : Fin n → G) :
    Set.image r '' ProPGrothendieck.MarkedSurfaceGroups.MarkInertiaGroups c = ProPGrothendieck.MarkedSurfaceGroups.MarkInertiaGroups (r ∘ c) := by
  have key (i d) : r '' (AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (d * c i * d⁻¹) : Set G) = AbsoluteGrothendieck.ProcyclicUniformWeights.Cyc (r d * r (c i) * (r d)⁻¹) := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg SetLike.coe (Cusps.ProPQuotient.map_closure_zpowers (f := r.toMonoidHom) r.continuous _)
  rw [ProPGrothendieck.MarkedSurfaceGroups.MarkInertiaGroups, Set.image_insert_eq, Set.image_singleton, map_one]
  refine congrArg (insert _) (Set.ext fun S => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
    exact ⟨i, r d, key i d⟩
  · rintro ⟨i, d, rfl⟩
    obtain ⟨d, rfl⟩ := onto d
    exact ⟨_, ⟨i, d, rfl⟩, key i d⟩

variable [Fact p.Prime]

theorem exists_geometric (hX : IsProHyperbolic p X) : ∃ (k : Type) (_ : Field k) (_ : NumberField k) (C : FieldCurve k)
    (h : ProPGrothendieck.Ge C.F →* X.Δ), ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} X.inertiaSets C.F C.cusps h := by
  obtain ⟨g, n, hgn, type⟩ := hX.type
  obtain ⟨a, b, c, presentation, cusps⟩ := exists_presentation type
  obtain ⟨k, _, _, X₀, hX₀, type₀, ⟨M⟩⟩ := AnabelianReciprocityLaw.exists_model_of_type hgn
  obtain ⟨a₀, b₀, c₀, presentation₀, cusps₀⟩ := type₀.exists_presentation
  obtain ⟨r, onto, rfl, ker⟩ :=
    exists_maximalQuotient ((Extension.isSurfacePresentation_iff _ _ _).2 presentation₀) presentation
  obtain ⟨h, -, hh⟩ := M.exists_geometric hX₀
  obtain ⟨curve, hc, hs, hker, hyperbolic, inertia⟩ := hh p Fact.out
  have : CompactSpace (ProPGrothendieck.Ge M.C.F) := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  refine ⟨k, inferInstance, inferInstance, M.C, r.toMonoidHom.comp h, curve, r.continuous.comp hc, onto.comp hs,
    Subgroup.ext fun s => ?_, hyperbolic, ?_⟩
  · have : h.ker = M.C.kernel.subgroupOf (ProPGrothendieck.Ge M.C.F) :=
      hker.trans (Subgroup.ext fun t => (AnabelianReciprocityLaw.Layers.Library.mem_kernel_iff M.C t).symm)
    change r (h s) = 1 ↔ _
    rw [ker, forall_pQuotient_iff h (hc.isClosedMap.isQuotientMap hc hs), this, Eigenforms.Smooth.mem_proKernel_iff]
  · rw [cusps, ← image_inertiaSets onto, ← cusps₀, inertia]
    ext H
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      exact ⟨V, hV, Set.image_image _ _ _⟩
    · rintro ⟨V, hV, rfl⟩
      exact ⟨_, ⟨V, hV, rfl⟩, Set.image_image _ _ _⟩

theorem exists_mul_ne (hX : IsProHyperbolic p X) : ∃ x y : X.Δ, x * y ≠ y * x := by
  obtain ⟨k, _, _, C, h, -, -, -, ker, ⟨x, y, ne⟩, -⟩ := exists_geometric hX
  refine ⟨h x, h y, fun e => ne (ker.le (MonoidHom.mem_ker.2 ?_))⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, e, mul_inv_cancel_right, mul_inv_cancel]

end MainClauses.AnabelianReciprocity.ProP.Punctured
