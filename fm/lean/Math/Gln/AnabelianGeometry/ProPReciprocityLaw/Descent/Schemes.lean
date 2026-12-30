import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open CategoryTheory AlgebraicGeometry Topology AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join

variable {p : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K}

namespace ProModel
variable (M : ProModel p X k)

theorem kernel_le_ker : M.C.kernel ≤ M.f.ker := fun s hs =>
  (M.eq_one_iff ⟨s, M.C.kernel_le_geometric hs⟩).2 fun _ h _ => h hs

def conj (e : X.E) : ProModel p X k where
  C := M.C
  cusps := M.cusps
  θ := M.θ.comp (X.proj e : AlgebraicClosure K →+* AlgebraicClosure K)
  θ_algebraMap x := (congrArg M.θ ((X.proj e).commutes x)).trans (M.θ_algebraMap x)
  f := (MulAut.conj e⁻¹).toMonoidHom.comp M.f
  continuous := (continuous_const.mul M.continuous).mul continuous_const
  proj_apply s y := by simp [M.proj_apply]
  map := by
    rw [← Subgroup.map_map, M.map]
    exact Subgroup.Normal.map_conj_eq _ e⁻¹
  eq_one_iff s := (MulAut.conj e⁻¹).map_eq_one_iff.trans (M.eq_one_iff s)

theorem exists_conj (θ : AlgebraicClosure K →+* M.C.Ω)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)) :
    ∃ e, ∀ y, (M.conj e).θ y = θ y := by
  let _ := ((algebraMap k M.C.Ω).comp (algebraMap K k)).toAlgebra
  let _ := M.θ.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) M.C.Ω :=
    .of_algebraMap_eq fun x => (M.θ_algebraMap x).symm
  let τ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨θ, hθ⟩
  obtain ⟨e, he⟩ := X.surjective (τ.restrictNormal' (AlgebraicClosure K))
  exact ⟨e, fun y => (congrArg M.θ (AlgEquiv.congr_fun he y)).trans
    (τ.restrictNormal_commutes (AlgebraicClosure K) y)⟩

end ProModel

namespace Descent

theorem isPGroup_quotient_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    IsPGroup p (G ⧸ N) ↔ ∀ x : G, ∃ n : ℕ, x ^ p ^ n ∈ N :=
  QuotientGroup.forall_mk.trans <|
    forall_congr' fun x => exists_congr fun n => QuotientGroup.eq_one_iff (x ^ p ^ n)

theorem isPGroup_quotient_comap {G H : Type*} [Group G] [Group H] (π : G →* H) {N : Subgroup H}
    [N.Normal] (h : IsPGroup p (H ⧸ N)) : IsPGroup p (G ⧸ N.comap π) := by
  rw [isPGroup_quotient_iff] at h ⊢
  simpa using fun x => h (π x)

theorem forall_pQuotient_iff {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (π : G →* H) (hπ : IsQuotientMap π) (s : G) :
    (∀ N : OpenNormalSubgroup H, IsPGroup p (H ⧸ N.toSubgroup) → π s ∈ N) ↔
      ∀ N : OpenNormalSubgroup G, π.ker ≤ N.toSubgroup → IsPGroup p (G ⧸ N.toSubgroup) → s ∈ N := by
  refine ⟨fun h N hN hp => ?_, fun h N hp => ?_⟩
  · simp only [isPGroup_quotient_iff] at h hp
    have e := Subgroup.comap_map_eq_self hN
    have ho : IsOpen ((N.toSubgroup.map π).comap π : Set G) := e.symm ▸ N.isOpen
    exact e.le <| h ⟨⟨N.toSubgroup.map π, hπ.isOpen_preimage.1 ho⟩, N.isNormal'.map π hπ.surjective⟩ <|
      hπ.surjective.forall.2 fun x => (hp x).imp fun n hn => ⟨_, hn, map_pow π x _⟩
  · exact h ⟨N.toOpenSubgroup.comap π hπ.continuous, N.isNormal'.comap π⟩ (Subgroup.ker_le_comap π _)
      (isPGroup_quotient_comap π hp)

variable {C : Over (Spec (.of k))} {D : FieldCurve k}

theorem nonempty_genericPoint (hC : IsProper C.hom) (hD : D.cusps = ∅) (η : Spec (.of D.F) ⟶ C.left)
    (hη : η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap k D.F))) (h₁ : IsPreimmersion η)
    (h₂ : IsDominant η) : Nonempty (GenericPoint C D) := by
  refine ⟨η, hη, h₁, h₂, fun v _ hv => iff_of_true (by simp [hD]) ?_⟩
  have h : UniversallyClosed C.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨g, hg, -⟩ := h.1
    { R := v, K := D.F, i₁ := η, i₂ := Model.specMap ((algebraMap k D.F).codRestrict v hv)
      commSq := ⟨by rw [hη, Model.specMap_comp]; rfl⟩ }
  exact ⟨g, hg⟩

variable [CharZero k]

omit [Algebra K k] in
theorem forall_eq_one_iff {ξ : SectionsAndComplements.GeomPoint C} {G : GenericPoint C D} (P : Comparison G ξ)
    (f : SectionsAndComplements.EtaleFundamentalGroup ξ →* X.E) :
    (∀ γ : D.geometric.map P.φ, f γ = 1 ↔ ∀ N : OpenNormalSubgroup (D.geometric.map P.φ),
      IsPGroup p (_ ⧸ N.toSubgroup) → γ ∈ N) ↔
    ∀ s : D.geometric, f.comp P.φ s = 1 ↔ ∀ N : OpenNormalSubgroup D.geometric,
      D.kernel.subgroupOf D.geometric ≤ N.toSubgroup → IsPGroup p (_ ⧸ N.toSubgroup) → s ∈ N := by
  have := t2Space_pi1 ξ
  have : CompactSpace D.geometric := isCompact_iff_compactSpace.1 D.isClosed_geometric.isCompact
  have hc : Continuous (P.φ.subgroupMap D.geometric) :=
    (P.continuous.comp continuous_subtype_val).subtype_mk _
  have hs := P.φ.subgroupMap_surjective D.geometric
  refine hs.forall.trans (forall_congr' fun s => iff_congr .rfl ?_)
  rw [forall_pQuotient_iff _ (hc.isClosedMap.isQuotientMap hc hs), Subgroup.ker_subgroupMap, P.ker]

variable {θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k}

theorem nonempty_proModel (h : IsCurveAlong p X θ) : Nonempty (ProModel p X k) := by
  obtain ⟨C, h₁, h₂, h₃, ξ, f, Γ, hθ, hΓ, hmap, hker⟩ := h
  have hC : IsSmoothCurve C := ⟨h₁, inferInstance, inferInstance, h₃⟩
  obtain ⟨D, hD, ⟨G⟩⟩ : ∃ D : FieldCurve k, D.cusps = ∅ ∧ Nonempty (GenericPoint C D) := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve k C hC
    exact ⟨{ D with cusps := ∅, finite := Set.finite_empty }, rfl,
      nonempty_genericPoint h₂ rfl G.η G.comp_hom G.isPreimmersion G.isDominant⟩
  obtain ⟨P⟩ := (comparisonExists k C D G hC).2 ξ
  obtain rfl : Γ = D.geometric.map P.φ :=
    SetLike.coe_injective ((Set.ext hΓ).trans (setOf_above_one P))
  exact ⟨{
    C := D
    cusps := hD
    θ := P.ι.toRingHom.comp θ.toRingHom
    θ_algebraMap x := (congrArg P.ι ((θ.commutes x).trans
      (IsScalarTower.algebraMap_apply K k _ x))).trans (P.ι.commutes _)
    f := f.toMonoidHom.comp P.φ
    continuous := f.continuous.comp P.continuous
    proj_apply s y :=
      (congrArg P.ι (hθ _ _ ((above_iff_restrict P).2 rfl) y)).trans (restrict_apply P.ι s _)
    map := SetLike.coe_injective ((Set.image_comp f P.φ _).trans hmap)
    eq_one_iff := (forall_eq_one_iff P f.toMonoidHom).1 hker }⟩

variable (θ) in
theorem isCurveAlong_of_proModel (M : ProModel p X k) : IsCurveAlong p X θ := by
  obtain ⟨C, h₁, h₂, h₃, ⟨G⟩⟩ : ∃ C : Over (Spec (.of k)), SmoothOfRelativeDimension 1 C.hom ∧
      IsProper C.hom ∧ GeometricallyConnected C.hom ∧ Nonempty (GenericPoint C M.C) := by
    have := IntermediateField.essFiniteType_iff.2 M.C.fg
    obtain ⟨S, g, η, h₁, h₂, _, hη, hp, hd⟩ := Model.exists_completeModel k _ M.C.trdeg M.C.constants
    exact ⟨.mk g, h₁, h₂, Model.geometricallyConnected_of_geometricallyIntegral g,
      nonempty_genericPoint h₂ M.cusps η hη hp hd⟩
  obtain ⟨⟨ξ⟩, hP⟩ := comparisonExists k C M.C G ⟨h₁, inferInstance, inferInstance, h₃⟩
  obtain ⟨P⟩ := hP ξ
  obtain ⟨e, he⟩ := M.exists_conj (P.ι.toRingHom.comp θ.toRingHom) fun x =>
    (congrArg P.ι ((θ.commutes x).trans (IsScalarTower.algebraMap_apply K k _ x))).trans (P.ι.commutes _)
  obtain ⟨f, hf⟩ := exists_descent P (M.conj e).f (M.conj e).continuous
    (P.ker.le.trans (M.conj e).kernel_le_ker)
  have hmap : M.C.geometric.map (f.toMonoidHom.comp P.φ) = X.Δ := hf ▸ (M.conj e).map
  refine ⟨C, h₁, h₂, h₃, ξ, f, M.C.geometric.map P.φ,
    P.surjective.forall.2 fun s σ h y => P.ι.injective ?_, Set.ext_iff.1 (setOf_above_one P).symm,
    (Set.image_comp f P.φ _).symm.trans (congrArg SetLike.coe hmap),
    (forall_eq_one_iff P f.toMonoidHom).2 (hf ▸ (M.conj e).eq_one_iff)⟩
  change P.ι (θ (X.proj (f.toMonoidHom.comp P.φ s) y)) = P.ι (σ (θ y))
  rw [← (P.above_iff s σ).1 h, hf]
  exact (he _).symm.trans (((M.conj e).proj_apply s y).trans (congrArg s (he y)))

theorem curveAlongIffModel (p : ℕ) : CurveAlongIffModel p := fun K k _ _ _ _ _ θ =>
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  ⟨nonempty_proModel, fun ⟨M⟩ => isCurveAlong_of_proModel θ M⟩

end Descent
end MainClauses.AnabelianReciprocity.ProP
