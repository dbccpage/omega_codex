import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.FieldOfModuli
import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.TrigonalStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Polynomial Tower.Example AnabelianReciprocity.Forms.HyperbolicCurveLGroup AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
  AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open AnabelianReciprocity.Forms.HyperbolicCurveLGroup.SurfaceGroup (c)

variable {n : ℕ} {N : Subgroup (ProSurface 0 n)}

theorem mem_closure_loops (hN : IsOpen (N : Set (ProSurface 0 n))) {i : Fin n} {d} {y : N}
    (hy : y.1 ∈ inn d '' inertia 0 i) : y ∈ closure {x : N | ∃ (i : Fin n) (k : ℕ), IsConj (η (c i) ^ k) x.1} := by
  obtain ⟨x, hx, e⟩ := hy
  refine hN.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
    (s := {x | ∃ (i : Fin n) (k : ℕ), IsConj (η (c i) ^ k) x}) ?_
  rw [Set.mem_preimage, ← e]
  exact map_mem_closure (map_continuous (inn d)) ((closure_range_zpow_eq_pow _).le hx)
    (Set.forall_mem_range.2 fun k => ⟨i, k, isConj_iff.2 ⟨d, rfl⟩⟩)

variable {K k : Type} [Field K] [CharZero K] [Field k] [Algebra K k] [Algebra.IsAlgebraic K k] [IsAlgClosed k]
  {Y : AnabelianReciprocityLaw.Extension K} (M : Y.Model K) {p : Fin n → Option k}

theorem exists_fillsCuspsOfCover {D : AnabelianReciprocityLaw.FieldCurve K} (hM : M.C = D) {θ : k →ₐ[K] D.Ω} [Algebra k[X] D.Ω]
    [Algebra (RatFunc k) D.Ω] [IsScalarTower k[X] (RatFunc k) D.Ω] [IsAlgClosure (RatFunc k) D.Ω]
    (P : IsProjection θ) (complete : D.cusps = ∅) {μ} (hμ : IsMarking (Ω := D.Ω) p μ)
    (hN : IsOpen (N : Set (ProSurface 0 n))) (range : ∀ γ, γ ∈ P.toLine.range ↔ μ γ ∈ N) :
    ∃ q : N →ₜ* Y.Δ, FillsCuspsOfCover q ∧ ∀ τ e β, Line.Acts μ τ e β → (∀ x ∈ D.F, e x = x) →
      ∃ y : Y.E, ∀ x x' : N, β x = x' → q x' = MulAut.conjNormal y (q x) := by
  subst hM
  have : CompactSpace M.C.geometric := isCompact_iff_compactSpace.1 M.C.isClosed_geometric.isCompact
  let ν := (μ.1.comp P.toLine).codRestrict N fun s => (range _).1 ⟨s, rfl⟩
  have hν : Continuous ν := (μ.continuous.comp P.continuous_toLine).subtype_mk _
  have onto : Surjective ν := fun ⟨x, hx⟩ => by
    obtain ⟨γ, rfl⟩ := hμ.surjective x
    obtain ⟨s, rfl⟩ := (range γ).2 hx
    exact ⟨s, rfl⟩
  have unramified {z V γ} (hz : z ∉ Set.range p) (hV : LiesOver V z) (hγ : γ ∈ inertiaAt k V) : μ γ = 1 :=
    hμ.ker.ge (inertiaAt_subset_inertiaOff hz hV hγ)
  have mem {z : Option k} {V γ} (hV : LiesOver V z) (hγ : γ ∈ inertiaAt k V) (h : μ γ ∈ N) :
      γ ∈ (toGeometric M).ker.map P.toLine := by
    obtain ⟨t, rfl⟩ := (range γ).2 h
    exact ⟨t, inertia_trivial M (V := ⟨V, P.mem_places.2 ⟨z, hV⟩⟩) (by simp [complete]) ⟨t, hγ, rfl⟩, rfl⟩
  have continuous : Continuous (toGeometric M) := (M.continuous.comp continuous_subtype_val).subtype_mk _
  have ker : μ.1.ker ≤ (toGeometric M).ker.map P.toLine := hμ.ker.trans_le <|
    inertiaOff_le (P.continuous_toLine.isClosedMap _ (isClosed_singleton.preimage continuous))
      fun z hz V hV γ hγ => mem hV hγ ((unramified hz hV hγ).symm ▸ N.one_mem)
  obtain ⟨q, hq⟩ := DoubleCover.exists_factorisation ν hν onto (toGeometric M) continuous fun s hs =>
    (Subgroup.mem_map_iff_mem P.toLine_injective).1 (ker (congrArg Subtype.val hs))
  refine ⟨q, ⟨fun x => ?_, le_antisymm (onto.forall.2 fun s hs => ?_) ?_⟩, fun τ e β h he => ?_⟩
  · obtain ⟨s, hs, e⟩ := M.map.ge x.2
    exact ⟨ν ⟨s, hs⟩, (hq _).trans (Subtype.ext e)⟩
  · refine ker_toGeometric_le M (.comap ν (.topologicalClosure _)) (isClosed_closure.preimage hν)
      (fun V _ t ht => ?_) ((hq s).symm.trans hs)
    obtain ⟨z, hz⟩ := P.mem_places.1 V.2
    obtain ⟨i, rfl⟩ | hp := em (z ∈ Set.range p)
    · obtain ⟨d, hd⟩ := hμ.cusp i V hz
      exact closure_mono Subgroup.subset_closure (mem_closure_loops hN (y := ν t) (hd.le ⟨P.toLine t, ht, rfl⟩))
    · exact Subgroup.ker_le_comap _ _ (Subtype.ext (unramified hp hz (γ := P.toLine t) ht))
  · refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun x ⟨i, m, hx⟩ => ?_)
      (isClosed_singleton.preimage q.continuous)
    obtain ⟨u, hu⟩ := isConj_iff.1 hx
    obtain ⟨V, hV⟩ := exists_liesOver (Ω := M.C.Ω) (p i)
    obtain ⟨d, hd⟩ := hμ.cusp i V hV
    obtain ⟨γ, hγ, e⟩ := hd.ge ⟨η (c i) ^ m, subset_closure (Subgroup.npow_mem_zpowers _ m), rfl⟩
    obtain ⟨δ, hδ⟩ := hμ.surjective (u * d⁻¹)
    have image : μ (δ * γ * δ⁻¹) = x := by simp [hδ, e, ← hu, mul_assoc]
    obtain ⟨t, ht, e⟩ := mem (hV.smul δ) ((inertiaAt_smul δ).ge ⟨γ, hγ, rfl⟩) (image ▸ x.2)
    obtain rfl : ν t = x := Subtype.ext ((congrArg μ e).trans image)
    exact (hq t).trans ht
  · obtain ⟨s, hs⟩ : ∃ s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω, ∀ x, e x = s x :=
      ⟨.ofRingEquiv (f := e) fun x => he x x.2, fun _ => rfl⟩
    refine ⟨M.f s, onto.forall.2 fun t x' hx => ?_⟩
    obtain rfl : x' = ν (MulAut.conjNormal s t) :=
      Subtype.ext (hx.symm.trans (h.conj (P.toLine t) (P.toLine _) (by simp [hs])))
    rw [hq, hq]
    exact Subtype.ext (by simp)

open Moduli in
theorem exists_model (models : ModelsExist) (K : Type) [Field K] [NumberField K] [Algebra K k] [IsGalois K k]
    [CharZero k] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω] [Algebra k[X] Ω]
    [Algebra (RatFunc k) Ω] [IsScalarTower K k Ω] [IsScalarTower K k[X] Ω] [IsScalarTower k k[X] Ω]
    [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {μ} (hμ : IsMarking (Ω := Ω) p μ)
    (hN : IsOpen (N : Set (ProSurface 0 n))) (rigid : ∀ y, (∀ x, y * x * y⁻¹ ∈ N ↔ x ∈ N) → y ∈ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (Y : AnabelianReciprocityLaw.Extension L) (M : Y.Model L)
      (q : N →ₜ* Y.Δ), M.C.cusps = ∅ ∧ FillsCuspsOfCover q ∧
      ∀ (σ : k ≃ₐ[K] k) e β, Line.Acts μ σ.toRingEquiv e β → Realises q β := by
  obtain ⟨T, hT, fixed⟩ := exists_invariants K (H := N.comap μ.1) (hN.preimage μ.continuous) fun δ h =>
    rigid (μ δ) (hμ.surjective.forall.2 fun γ => by rw [← map_inv μ, ← map_mul μ, ← map_mul μ]; exact h γ)
  have := finiteDimensional_constantField K k T
  have : NumberField (constantField K k T) := .of_module_finite K _
  obtain ⟨Y, M, hM⟩ := models _ (curve K k T)
  obtain ⟨q, fills, action⟩ := exists_fillsCuspsOfCover M hM (isProjection K k T) rfl hμ hN fun γ =>
    (mem_range_toLine K k T γ).trans (hT γ).symm
  refine ⟨_, _, this, inferInstance, Y, M, q, by rw [hM], fills, fun σ e β he keeps => action _ _ _ he ?_⟩
  refine fun x (hx : x ∈ functionField K k T) =>
    apply_eq_of_mem_functionField (T := T) (σ := σ) he.semilinear (fixed σ e he.semilinear fun γ => ?_) x hx
  have := keeps (μ (he.semilinear.restrict γ))
  rwa [he.restrict] at this

theorem coverWithoutAutomorphismsHasModel_of_modelsExist (models : ModelsExist) : CoverWithoutAutomorphismsHasModel := fun K _ _ _ _ _ _ hμ => exists_model models K hμ

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
