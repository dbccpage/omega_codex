import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Continuity

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function Polynomial

open Markings AnabelianReciprocityLaw.Layers.Places Filter

variable {K k : Type} [Field K] [Field k] [Algebra K k] {Y : AnabelianReciprocityLaw.FieldCurve K} {θ : k →ₐ[K] Y.Ω}

structure IsProjection (θ : k →ₐ[K] Y.Ω) [Algebra k[X] Y.Ω] : Prop where
  constants : ∀ c, algebraMap k[X] Y.Ω (C c) = θ c
  mem : algebraMap k[X] Y.Ω X ∈ Y.F

theorem IsProjection.semilinear [Algebra k[X] Y.Ω] (P : IsProjection θ) (σ : k →+* k) (s : Y.Ω ≃ₐ[Y.F] Y.Ω)
    (h : ∀ c, θ (σ c) = s (θ c)) : Semilinear σ (s : Y.Ω →+* Y.Ω) :=
  RingHom.congr_fun (f := (s : Y.Ω →+* Y.Ω).comp (algebraMap k[X] Y.Ω))
    (g := (algebraMap k[X] Y.Ω).comp (mapRingHom σ))
    (ringHom_ext (by simp [P.constants, h]) (by simpa using s.commutes ⟨_, P.mem⟩))

variable [Algebra.IsAlgebraic K k]

theorem exists_projection (θ : k →ₐ[K] Y.Ω) : ∃ (_ : Algebra k[X] Y.Ω) (_ : Algebra (RatFunc k) Y.Ω),
    IsScalarTower k[X] (RatFunc k) Y.Ω ∧ IsAlgClosure (RatFunc k) Y.Ω ∧ IsProjection θ := by
  obtain ⟨t, ht⟩ := trdeg_ne_zero_iff.1 (Y.trdeg.trans_ne one_ne_zero)
  let _ : Algebra k[X] Y.Ω := (aevalTower θ t).toAlgebra
  have : IsScalarTower K k[X] Y.Ω := .of_algHom (aevalTower θ t)
  have : FaithfulSMul k[X] Y.Ω := by
    let _ := θ.toAlgebra
    have : IsScalarTower K k Y.Ω := .of_algHom θ
    exact (faithfulSMul_iff_algebraMap_injective ..).2 <| transcendental_iff_injective.1 <|
      Transcendental.extendScalars k (mt IntermediateField.isAlgebraic_iff.2 ht)
  have : Algebra.IsAlgebraic k[X] Y.Ω := by
    have h := (trdeg_add_eq K k[X] (A := Y.Ω)).trans (trdeg_add_eq K Y.F).symm
    rw [← trdeg_add_eq K k, trdeg_eq_zero (A := k), trdeg_eq_zero (R := Y.F), Y.trdeg,
      Polynomial.trdeg_of_isDomain, zero_add, add_comm 1, add_comm 1, Cardinal.add_one_inj] at h
    exact trdeg_eq_zero_iff.1 h
  let _ := RatFunc.liftAlgebra k Y.Ω
  have := RatFunc.isScalarTower_liftAlgebra k Y.Ω
  exact ⟨_, _, this, ⟨inferInstance, .extendScalars (RatFunc.algebraMap_injective k)⟩,
    aevalTower_C θ t, (aevalTower_X θ t).symm.subst t.2⟩

variable [IsAlgClosed k]

theorem forall_isAlgebraic (θ : k →ₐ[K] Y.Ω) {p : Y.Ω → Prop} : (∀ x, IsAlgebraic K x → p x) ↔ ∀ c, p (θ c) :=
  ⟨fun h c => h _ ((Algebra.IsAlgebraic.isAlgebraic c).algHom θ), fun h _ hx =>
    let ⟨c, hc⟩ := hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) θ; hc ▸ h c⟩

namespace IsProjection
variable [Algebra k[X] Y.Ω] [Algebra (RatFunc k) Y.Ω] [IsScalarTower k[X] (RatFunc k) Y.Ω] (P : IsProjection θ)

def toLine : Y.geometric →* Y.Ω ≃ₐ[RatFunc k] Y.Ω :=
  .mk' (fun s => .ofRingEquiv (f := s.1.toRingEquiv) fun f => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective k[X] f
    have := P.semilinear (.id k) s fun c => ((forall_isAlgebraic θ).1 ((Y.mem_geometric s).1 s.2) c).symm
    simpa [← IsScalarTower.algebraMap_apply] using congr($(this p) / $(this q))) fun _ _ => rfl

@[simp] theorem toLine_apply (s x) : P.toLine s x = s.1 x := rfl

theorem toLine_injective : Injective P.toLine := fun _ _ h => Subtype.ext (AlgEquiv.ext fun x => congr($h x))

theorem continuous_toLine : Continuous P.toLine := continuous_of_isLocallyConstant _ fun x =>
  (isLocallyConstant_apply (F := Y.F) x).comp_continuous continuous_subtype_val

theorem exists_generators : ∃ T : Finset Y.Ω, ∀ γ : Y.Ω ≃ₐ[RatFunc k] Y.Ω, (∀ x ∈ T, γ x = x) →
    γ ∈ P.toLine.range := by
  refine Y.fg.imp fun T hT γ hγ => ?_
  have hc (c) : γ (θ c) = θ c := by simp [← P.constants]
  have := apply_eq_of_mem_adjoin (F := K)
    (.ofRingEquiv (f := γ.toRingEquiv) fun c => by simpa using hc (algebraMap K k c)) hγ
  exact ⟨⟨.ofRingEquiv (f := γ.toRingEquiv) fun x => this x (hT.ge x.2),
    (Y.mem_geometric _).2 ((forall_isAlgebraic θ).2 hc)⟩, rfl⟩

variable [Algebra.IsAlgebraic (RatFunc k) Y.Ω]

theorem isOpen_range : IsOpen (Set.range P.toLine) :=
  let ⟨T, hT⟩ := P.exists_generators
  P.toLine.range.isOpen_of_mem_nhds
    ((T.eventually_all.2 fun x _ => (isLocallyConstant_apply x).eventually_eq 1).mono hT)

include P in
theorem mem_places {V : ValuationSubring Y.Ω} : V ∈ Y.places ↔ ∃ z : Option k, Markings.LiesOver V z := by
  have : (∀ x, IsAlgebraic K x → x ∈ V) ↔ ∀ c, algebraMap k[X] Y.Ω (C c) ∈ V := by
    simp only [P.constants, forall_isAlgebraic θ]
  exact ⟨fun h => exists_point h.1 (this.1 h.2), fun ⟨_, h⟩ => ⟨h.ne_top, this.2 h.constants⟩⟩

theorem eventually_unramified : ∀ᶠ z : k in cofinite, ∀ V, Markings.LiesOver V (some z) →
    inertiaAt k V ⊆ P.toLine '' {s | s.1 ∈ Y.kernel} := by
  obtain ⟨T, hT⟩ := P.exists_generators
  have other (v : ValuationSubring Y.F) :
      ∀ᶠ z : k in cofinite, ∀ V, Markings.LiesOver V (some z) → V.comap (algebraMap Y.F Y.Ω) ≠ v := by
    by_cases! h : ∀ x, x ∈ v
    · exact .of_forall fun z V hV e => hV.ne_top <| top_unique fun x _ =>
        mem_of_isAlgebraic (F := Y.F) (V := V) (fun c => e.ge (h c)) (Y.algebraic.isAlgebraic x)
    · obtain ⟨x, hx⟩ := h
      exact (eventually_mem x.1).mono fun z hz V hV e => hx (e.le (hz V hV))
  filter_upwards [T.eventually_all.2 fun x _ => eventually_fixed (k := k) x,
    Y.finite.eventually_all.2 fun v _ => other v] with z hz hv V hV γ hγ
  obtain ⟨s, rfl⟩ := hT γ fun x hx => hz x hx V hV γ hγ
  exact ⟨s, Subgroup.le_topologicalClosure _
    (Subgroup.subset_closure ⟨V, P.mem_places.2 ⟨_, hV⟩, fun h => hv _ h V hV rfl, hγ⟩), rfl⟩

theorem exists_branchLocus [CharZero K] : ∃ S : Set k, S.Finite ∧ 0 ∈ S ∧ 1 ∈ S ∧
    (∀ σ : k ≃ₐ[K] k, S.MapsTo σ S) ∧
    inertiaOff Y.Ω (insert none (some '' S)) ≤ (Y.kernel.subgroupOf Y.geometric).map P.toLine := by
  have hB := ((eventually_cofinite.1 P.eventually_unramified).insert 1).insert 0
  have root (z : k) : z ∈ (minpoly K z).rootSet k :=
    mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral z), minpoly.aeval K z⟩
  have : CompactSpace Y.geometric := isCompact_iff_compactSpace.1 Y.isClosed_geometric.isCompact
  refine ⟨_, hB.biUnion fun z _ => (minpoly K z).rootSet_finite k, Set.mem_biUnion (.inl rfl) (root 0),
    Set.mem_biUnion (.inr (.inl rfl)) (root 1),
    fun σ => Set.mapsTo_iUnion₂_iUnion₂ fun _ _ => rootSet_mapsTo σ.toAlgHom,
    inertiaOff_le (P.continuous_toLine.isClosedMap _ (isClosed_closure.preimage continuous_subtype_val)) ?_⟩
  rintro (_ | z) hz
  · exact (hz (.inl rfl)).elim
  · exact by_contra fun h => hz (.inr ⟨z, Set.mem_biUnion (.inr (.inr h)) (root z), rfl⟩)

end IsProjection

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
