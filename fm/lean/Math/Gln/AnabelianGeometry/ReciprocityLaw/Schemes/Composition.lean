import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry Topology

namespace Join

section field
variable {k : Type} [Field k] {D : FieldCurve k}

def inertiaSubgroup (V : ValuationSubring D.Ω) : Subgroup (D.Ω ≃ₐ[D.F] D.Ω) where
  carrier := D.inertia V
  one_mem' x _ := by simp
  mul_mem' {s t} hs ht x hx := by
    have htx : t x ∈ V := by
      simpa using add_mem ((V.valuation_le_one_iff _).1 (ht x hx).le) hx
    simpa using V.valuation.map_add_lt (hs _ htx) (ht x hx)
  inv_mem' {s} hs x hx := by
    obtain ⟨y, rfl⟩ := s.surjective x
    have hy : y ∈ V := by
      by_contra hy
      have hy0 : y ≠ 0 := fun h => hy (h ▸ V.zero_mem)
      rw [← V.valuation_le_one_iff, not_le, V.valuation.one_lt_val_iff hy0] at hy
      have h := V.valuation.map_add_lt (hs _ ((V.valuation_le_one_iff _).1 hy.le)) hy
      rw [sub_add_cancel, map_inv₀ s, ← V.valuation.one_lt_val_iff (by simpa using hy0)] at h
      exact h.not_ge ((V.valuation_le_one_iff _).2 hx)
    rw [V.valuation.map_sub_swap]
    simpa using hs y hy

theorem isGalois [CharZero k] (D : FieldCurve k) : IsGalois D.F D.Ω :=
  have : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  {}

variable (ι : AlgebraicClosure k →ₐ[k] D.Ω)

theorem isAlgebraic_iff_mem_range {x : D.Ω} : IsAlgebraic k x ↔ ∃ y, ι y = x := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => hy ▸ (Algebra.IsAlgebraic.isAlgebraic y).algHom ι⟩
  exact hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) ι

def restrict : (D.Ω ≃ₐ[D.F] D.Ω) →* GaloisGroup k :=
  letI := ι.toAlgebra
  haveI := IsScalarTower.of_algHom ι
  IntermediateField.restrictRestrictAlgEquivMapHom k (AlgebraicClosure k) D.F D.Ω

theorem restrict_apply (s : D.Ω ≃ₐ[D.F] D.Ω) (y : AlgebraicClosure k) :
    ι (restrict ι s y) = s (ι y) :=
  letI := ι.toAlgebra
  haveI := IsScalarTower.of_algHom ι
  AlgEquiv.restrictNormal_commutes (s.restrictScalars k) (AlgebraicClosure k) y

theorem restrict_eq_iff {s : D.Ω ≃ₐ[D.F] D.Ω} {σ : GaloisGroup k} :
    restrict ι s = σ ↔ ∀ y, s (ι y) = ι (σ y) :=
  ⟨fun h y => h ▸ (restrict_apply ι s y).symm,
    fun h => AlgEquiv.ext fun y => ι.injective ((restrict_apply ι s y).trans (h y))⟩

theorem restrict_eq_one_iff {s : D.Ω ≃ₐ[D.F] D.Ω} : restrict ι s = 1 ↔ s ∈ D.geometric := by
  simp [restrict_eq_iff, FieldCurve.geometric, mem_fixingSubgroup_iff, isAlgebraic_iff_mem_range ι]

theorem continuous_restrict : Continuous (restrict ι) := by
  refine continuous_of_continuousAt_one _ (continuousAt_def.2 fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, _, hE⟩ := hU
  let b := Module.finBasis k E
  have h : ∀ᶠ s : D.Ω ≃ₐ[D.F] D.Ω in 𝓝 1, ∀ i, s (ι (b i)) = ι (b i) :=
    Filter.eventually_all.2 fun i =>
      (stabilizer_isOpen_of_isIntegral (K := D.F) (ι (b i))).mem_nhds (one_mem _)
  filter_upwards [h] with s hs
  have : (restrict ι s).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => ι.injective ((restrict_apply ι s _).trans (hs i))
  exact hE fun x => LinearMap.congr_fun this x

theorem restrict_surjective [CharZero k] : Function.Surjective (restrict ι) := by
  have := isGalois D
  have h : IntermediateField.fixedField (restrict ι).range = ⊥ := by
    refine eq_bot_iff.2 fun y hy => ?_
    obtain ⟨z, hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := D.F) (ι y)).2 fun s =>
      (restrict_apply ι s y).symm.trans (congrArg ι (hy ⟨_, s, rfl⟩))
    have hk : z ∈ algebraicClosure k D.F :=
      mem_algebraicClosure_iff.2 <| (isAlgebraic_algebraMap_iff (algebraMap D.F D.Ω).injective).1 <|
        (isAlgebraic_iff_mem_range ι).2 ⟨y, hz.symm⟩
    rw [D.constants] at hk
    obtain ⟨c, rfl⟩ := hk
    exact ⟨c, ι.injective ((ι.commutes c).trans hz)⟩
  rw [← MonoidHom.range_eq_top, ← IntermediateField.fixingSubgroup_bot, ← h]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨(restrict ι).range, (isCompact_range (continuous_restrict ι)).isClosed⟩).symm

theorem exists_factor {K : Type} [Field K] [Algebra K k] (θ : AlgebraicClosure K →+* D.Ω)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)) :
    ∃ θ' : AlgebraicClosure K →ₐ[K] AlgebraicClosure k, ∀ y, ι (θ' y) = θ y := by
  have h (y) : θ y ∈ ι.range := (isAlgebraic_iff_mem_range ι).1 <|
    ((Algebra.IsIntegral.isIntegral (R := K) y).map_of_comp_eq (algebraMap K k) θ
      (RingHom.ext hθ).symm).isAlgebraic
  let e := AlgEquiv.ofInjectiveField ι
  let θ' := e.symm.toRingHom.comp (θ.codRestrict ι.range h)
  have h' (y) : ι (θ' y) = θ y := congrArg Subtype.val (e.apply_symm_apply ⟨θ y, h y⟩)
  refine ⟨⟨θ', fun x => ι.injective ((h' _).trans ?_)⟩, h'⟩
  rw [hθ, IsScalarTower.algebraMap_apply K k (AlgebraicClosure k)]
  exact (ι.commutes _).symm

end field

section fundamentalGroup
variable {k : Type} [Field k] {C : Over (Spec (.of k))} {ξ : SectionsAndComplements.GeomPoint C}

theorem t2Space_pi1 (ξ : SectionsAndComplements.GeomPoint C) : T2Space (SectionsAndComplements.EtaleFundamentalGroup ξ) := by
  let (Y : SectionsAndComplements.Cover C) : TopologicalSpace ((SectionsAndComplements.fibre ξ).obj Y) := ⊥
  have (Y : SectionsAndComplements.Cover C) : DiscreteTopology ((SectionsAndComplements.fibre ξ).obj Y) := ⟨rfl⟩
  refine T2Space.of_injective_continuous
    (f := fun (γ : SectionsAndComplements.EtaleFundamentalGroup ξ) (Y : SectionsAndComplements.Cover C) (y : (SectionsAndComplements.fibre ξ).obj Y) =>
      (γ.hom.app Y y : (SectionsAndComplements.fibre ξ).obj Y)) (fun γ δ h => ?_) ?_
  · ext Y y
    exact congr_fun₂ h Y y
  · exact continuous_pi fun Y => continuous_pi fun y =>
      continuous_iInf_dom (i := Y) (continuous_iInf_dom (i := y) continuous_induced_dom)

theorem conj_mem_cuspidalInertia (δ : SectionsAndComplements.EtaleFundamentalGroup ξ) {I : Set (SectionsAndComplements.EtaleFundamentalGroup ξ)}
    (hI : I ∈ cuspidalInertia ξ) : MulAut.conj δ '' I ∈ cuspidalInertia ξ := by
  obtain ⟨x, V, hV, p, rfl⟩ := hI
  refine ⟨x, V, hV, p ≪≫ δ, Set.ext fun γ => ?_⟩
  obtain ⟨γ, rfl⟩ := (MulAut.conj δ).surjective γ
  rw [(MulAut.conj δ).injective.mem_set_image]
  refine exists_congr fun s => and_congr_right fun _ => forall₄_congr fun Y y y' _ => ?_
  change _ ↔ (δ * γ * δ⁻¹ * δ).hom.app Y (p.hom.app Y y) = δ.hom.app Y (p.hom.app Y y')
  rw [inv_mul_cancel_right]
  exact (Iso.app δ Y).toEquiv.injective.eq_iff.symm

theorem image_conj_cuspidalInertia (δ : SectionsAndComplements.EtaleFundamentalGroup ξ) :
    Set.image (MulAut.conj δ) '' cuspidalInertia ξ = cuspidalInertia ξ :=
  Set.Subset.antisymm (fun _ ⟨_, hI, h⟩ => h ▸ conj_mem_cuspidalInertia δ hI) fun I hI =>
    ⟨_, conj_mem_cuspidalInertia δ⁻¹ hI, by simp [Set.image_image, mul_assoc]⟩

variable {D : FieldCurve k} {G : GenericPoint C D} (P : Comparison G ξ)

theorem above_iff_restrict {s : D.Ω ≃ₐ[D.F] D.Ω} {σ : GaloisGroup k} :
    SectionsAndComplements.Above (P.φ s) σ ↔ restrict P.ι s = σ := by
  rw [P.above_iff, restrict_eq_iff]

theorem above_one_iff {s : D.Ω ≃ₐ[D.F] D.Ω} : SectionsAndComplements.Above (P.φ s) 1 ↔ s ∈ D.geometric := by
  rw [above_iff_restrict, restrict_eq_one_iff]

theorem ker_le_geometric : P.φ.ker ≤ D.geometric := fun s hs => by
  rw [← above_one_iff P, MonoidHom.mem_ker.1 hs, ← map_one P.φ, above_one_iff]
  exact one_mem _

theorem setOf_above_one : {γ : SectionsAndComplements.EtaleFundamentalGroup ξ | SectionsAndComplements.Above γ 1} = P.φ '' D.geometric :=
  (P.surjective.image_preimage _).symm.trans (congrArg _ (Set.ext fun _ => above_one_iff P))

theorem exists_descent [CharZero k] {E : Type} [Group E] [TopologicalSpace E]
    (g : (D.Ω ≃ₐ[D.F] D.Ω) →* E) (hc : Continuous g) (hg : P.φ.ker ≤ g.ker) :
    ∃ f : SectionsAndComplements.EtaleFundamentalGroup ξ →ₜ* E, f.toMonoidHom.comp P.φ = g := by
  have := isGalois D
  have := t2Space_pi1 ξ
  have h : (P.φ.liftOfSurjective P.surjective ⟨g, hg⟩).comp P.φ = g :=
    MonoidHom.liftOfRightInverse_comp ..
  refine ⟨⟨P.φ.liftOfSurjective P.surjective ⟨g, hg⟩, ?_⟩, h⟩
  rw [← h] at hc
  exact (P.continuous.isClosedMap.isQuotientMap P.continuous P.surjective).continuous_iff.2 hc

include P in
theorem exists_projection [CharZero k] : ∃ pr : SectionsAndComplements.EtaleFundamentalGroup ξ →ₜ* GaloisGroup k,
    Function.Surjective pr ∧ ∀ (γ : SectionsAndComplements.EtaleFundamentalGroup ξ) σ, SectionsAndComplements.Above γ σ ↔ pr γ = σ := by
  obtain ⟨pr, h⟩ := exists_descent P (restrict P.ι) (continuous_restrict _) fun s hs =>
    (restrict_eq_one_iff _).2 (ker_le_geometric P hs)
  have hs := restrict_surjective P.ι
  rw [← h] at hs
  refine ⟨pr, Function.Surjective.of_comp (g := P.φ) hs, P.surjective.forall.2 fun s σ => ?_⟩
  rw [above_iff_restrict, ← h]
  rfl

theorem bijOn_iff {E : Type} [Group E] (f : SectionsAndComplements.EtaleFundamentalGroup ξ →* E) (Δ : Subgroup E) :
    Set.BijOn f {γ : SectionsAndComplements.EtaleFundamentalGroup ξ | SectionsAndComplements.Above γ 1} Δ ↔
      (f.comp P.φ).ker ⊓ D.geometric = D.kernel ∧ D.geometric.map (f.comp P.φ) = Δ := by
  rw [setOf_above_one P, ← P.ker]
  refine ⟨fun h => ⟨le_antisymm (fun s hs => ?_) (le_inf (fun s hs => ?_) (ker_le_geometric P)),
    SetLike.coe_injective ((Set.image_comp f P.φ _).trans h.image_eq)⟩, ?_⟩
  · exact h.injOn ⟨s, hs.2, rfl⟩ ⟨1, one_mem _, map_one _⟩ (hs.1.trans (map_one f).symm)
  · simp [MonoidHom.mem_ker.1 hs]
  · rintro ⟨h, rfl⟩
    rw [Subgroup.coe_map, MonoidHom.coe_comp, Set.image_comp]
    refine Set.InjOn.bijOn_image ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    exact P.φ.eq_iff.2 (h.le ⟨(f.comp P.φ).eq_iff.1 hst, D.geometric.mul_mem (inv_mem ht) hs⟩)

theorem image_cuspidalInertia [CharZero k] (hI : CuspidalInertiaEq) (hC : IsSmoothCurve C)
    {E : Type} [Group E] (f : SectionsAndComplements.EtaleFundamentalGroup ξ →* E) :
    Set.image f '' cuspidalInertia ξ = SetLike.coe '' {I : Subgroup E | ∃ V ∈ D.places,
      V.comap (algebraMap D.F D.Ω) ∈ D.cusps ∧ (I : Set E) = f.comp P.φ '' D.inertia V} := by
  rw [hI k C D G ξ P hC]
  ext I
  constructor
  · rintro ⟨_, ⟨V, hV, hc, rfl⟩, rfl⟩
    exact ⟨(inertiaSubgroup V).map (f.comp P.φ), ⟨V, hV, hc, rfl⟩, Set.image_comp f P.φ _⟩
  · rintro ⟨I, ⟨V, hV, hc, h⟩, rfl⟩
    exact ⟨_, ⟨V, hV, hc, rfl⟩, (h.trans (Set.image_comp f P.φ _)).symm⟩

end fundamentalGroup
end Join

open Join

section
variable {K k : Type} [Field K] [Field k] [CharZero k] [Algebra K k] {X : Extension K}

theorem nonempty_model_of (hF : FieldOfCurve) (hP : ComparisonExists) (hI : CuspidalInertiaEq)
    (h : X.IsCurveOver k) : Nonempty (X.Model k) := by
  obtain ⟨C, h₁, h₂, h₃, h₄, ξ, θ, f, hθ, hf, hc⟩ := h
  have hC : IsSmoothCurve C := ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨D, ⟨G⟩⟩ := hF k C hC
  obtain ⟨P⟩ := (hP k C D G hC).2 ξ
  obtain ⟨hker, hmap⟩ := (bijOn_iff P f.toMonoidHom X.Δ).1 hf
  exact ⟨{
    C := D
    θ := P.ι.toRingHom.comp θ.toRingHom
    θ_algebraMap x := (congrArg P.ι ((θ.commutes x).trans
      (IsScalarTower.algebraMap_apply K k _ x))).trans (P.ι.commutes _)
    f := f.toMonoidHom.comp P.φ
    continuous := f.continuous.comp P.continuous
    proj_apply s y :=
      (congrArg P.ι (hθ _ _ ((above_iff_restrict P).2 rfl) y)).trans (restrict_apply P.ι s _)
    ker := hker
    map := hmap
    cuspGroups := SetLike.coe_injective.image_injective
      (hc.trans (image_cuspidalInertia P hI hC f.toMonoidHom)) }⟩

theorem isCurveOver_of (hC : CurveOfField) (hP : ComparisonExists) (hI : CuspidalInertiaEq)
    (M : X.Model k) : X.IsCurveOver k := by
  obtain ⟨C, hC, ⟨G⟩⟩ := hC k M.C
  obtain ⟨⟨ξ⟩, hP⟩ := hP k C M.C G hC
  obtain ⟨P⟩ := hP ξ
  obtain ⟨θ, hθ⟩ := exists_factor P.ι M.θ M.θ_algebraMap
  obtain ⟨f, hf⟩ := exists_descent P M.f M.continuous (P.ker.le.trans (M.ker.ge.trans inf_le_left))
  refine ⟨C, hC.smooth, hC.separated, hC.quasiCompact, hC.connected, ξ, θ, f,
    P.surjective.forall.2 fun s σ h y => P.ι.injective ?_,
    (bijOn_iff P f.toMonoidHom X.Δ).2 (hf ▸ ⟨M.ker, M.map⟩),
    .trans ?_ (image_cuspidalInertia P hI hC f.toMonoidHom).symm⟩
  · change P.ι (θ (X.proj (f.toMonoidHom.comp P.φ s) y)) = P.ι (σ (θ y))
    rw [← (P.above_iff s σ).1 h, hθ, hθ, hf, M.proj_apply]
  · rw [hf, M.cuspGroups]

end

theorem curveOverIffModel_of (hF : FieldOfCurve) (hC : CurveOfField) (hP : ComparisonExists)
    (hI : CuspidalInertiaEq) : Step.CurveOverIffModel := fun K k _ _ _ _ _ =>
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  ⟨nonempty_model_of hF hP hI, fun ⟨M⟩ => isCurveOver_of hC hP hI M⟩

theorem curveIffCurveOver_of (hF : FieldOfCurve) (hP : ComparisonExists) :
    Step.CurveIffCurveOver := by
  intro K _ _ X
  refine exists_congr fun C => and_congr_right fun h₁ => and_congr_right fun h₂ =>
    and_congr_right fun h₃ => and_congr_right fun h₄ => exists_congr fun ξ => ?_
  obtain ⟨D, ⟨G⟩⟩ := hF K C ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨P⟩ := (hP K C D G ⟨h₁, h₂, h₃, h₄⟩).2 ξ
  obtain ⟨pr, hs, hpr⟩ := exists_projection P
  simp only [hpr]
  constructor
  · rintro ⟨f, hf, hc⟩
    refine ⟨.id _ _, ⟨f.toMonoidHom, f.continuous⟩, ?_, f.toEquiv.bijOn fun γ => ?_, hc⟩
    · rintro γ _ rfl y
      exact AlgEquiv.congr_fun (hf γ).symm y
    · exact (hf γ).symm.congr_left
  · rintro ⟨θ, f, hθ, hf, hc⟩
    obtain ⟨δ, hδ⟩ := hs (.ofBijective θ (Algebra.IsAlgebraic.algHom_bijective θ))
    have hproj (γ) : X.proj (f γ) = (pr δ)⁻¹ * (pr γ * pr δ) := by
      rw [eq_inv_mul_iff_mul_eq, hδ]
      exact AlgEquiv.ext (hθ γ _ rfl)
    have hconj (γ) : X.proj (f (MulAut.conj δ γ)) = pr γ := by
      rw [hproj]
      simp
    have hbij : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_one f).2 fun γ h => ?_, fun e => ?_⟩
      · refine hf.injOn ?_ (map_one pr) (h.trans (map_one f).symm)
        simpa [h, eq_inv_mul_iff_mul_eq] using hproj γ
      · obtain ⟨γ, hγ⟩ := hs (X.proj e)
        obtain ⟨γ', -, h⟩ := hf.surjOn (X.proj.eq_iff.1 ((hconj γ).trans hγ).symm)
        exact ⟨MulAut.conj δ γ * γ', by rw [map_mul f, h, mul_inv_cancel_left]⟩
    have := isGalois D
    have := P.surjective.compactSpace P.continuous
    let e : SectionsAndComplements.EtaleFundamentalGroup ξ ≃* X.E := (MulAut.conj δ).trans (.ofBijective f hbij)
    have he : Continuous e := by
      change Continuous fun γ => f (δ * γ * δ⁻¹)
      simp only [map_mul]
      fun_prop
    refine ⟨⟨e, he, he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv)⟩,
      fun γ => (hconj γ).symm, ?_⟩
    conv_lhs => rw [hc, ← image_conj_cuspidalInertia δ, Set.image_image]
    exact Set.image_congr' fun I => Set.image_image _ _ I

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
