import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.ModelCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open CategoryTheory AlgebraicGeometry AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

variable {p : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {X : Extension K}

variable (X) in
def PermutesCuspGroups : Prop := ∀ e : X.E, ∀ I ∈ X.cuspGroups, I.map (MulAut.conj e).toMonoidHom ∈ X.cuspGroups

namespace PuncturedModel
variable (M : PuncturedModel p X k)

def conj (hX : PermutesCuspGroups X) (e : X.E) : PuncturedModel p X k where
  C := M.C
  θ := M.θ.comp (X.proj e : AlgebraicClosure K →+* AlgebraicClosure K)
  θ_algebraMap x := (congrArg M.θ ((X.proj e).commutes x)).trans (M.θ_algebraMap x)
  f := (MulAut.conj e⁻¹).toMonoidHom.comp M.f
  continuous := (continuous_const.mul M.continuous).mul continuous_const
  proj_apply s y := by simp [M.proj_apply]
  map := by
    rw [← Subgroup.map_map, M.map]
    exact Subgroup.Normal.map_conj_eq _ e⁻¹
  eq_one_iff s := (MulAut.conj e⁻¹).map_eq_one_iff.trans (M.eq_one_iff s)
  cuspGroups := by
    refine Set.ext fun I => ⟨fun hI => ?_, fun ⟨V, hV, hc, h⟩ => ?_⟩
    · obtain ⟨V, hV, hc, h⟩ := M.cuspGroups.le (hX e I hI)
      refine ⟨V, hV, hc, ?_⟩
      rw [MonoidHom.coe_comp, Set.image_comp, ← h]
      simp [Set.image_image, mul_assoc]
    · convert hX e⁻¹ _ (M.mem_cuspGroups.2 ⟨V, hV, hc, rfl⟩)
      exact SetLike.coe_injective (h.trans (Set.image_comp (MulAut.conj e⁻¹) M.f _))

theorem exists_conj (hX : PermutesCuspGroups X) (θ : AlgebraicClosure K →+* M.C.Ω)
    (hθ : ∀ x : K, θ (algebraMap K _ x) = algebraMap k _ (algebraMap K k x)) :
    ∃ e, ∀ y, (M.conj hX e).θ y = θ y := by
  let _ := ((algebraMap k M.C.Ω).comp (algebraMap K k)).toAlgebra
  let _ := M.θ.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) M.C.Ω := .of_algebraMap_eq fun x => (M.θ_algebraMap x).symm
  let τ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨θ, hθ⟩
  obtain ⟨e, he⟩ := X.surjective (τ.restrictNormal' (AlgebraicClosure K))
  exact ⟨e, fun y => (congrArg M.θ (AlgEquiv.congr_fun he y)).trans
    (τ.restrictNormal_commutes (AlgebraicClosure K) y)⟩

theorem surjective [CharZero K] (M : PuncturedModel p X K) : Function.Surjective M.f := fun e => by
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X.proj e)
  have : X.proj e = X.proj (M.f s) := AlgEquiv.ext fun y => M.θ.injective ((hs y).trans (M.proj_apply s y).symm)
  obtain ⟨t, -, ht⟩ := M.map.ge (X.proj.eq_iff.1 this)
  exact ⟨s * t, by rw [map_mul, ht, mul_inv_cancel_left]⟩

theorem permutesCuspGroups [CharZero K] (M : PuncturedModel p X K) : PermutesCuspGroups X := fun e I hI => by
  obtain ⟨s, rfl⟩ := M.surjective e
  obtain ⟨V, hV, hc, rfl⟩ := M.mem_cuspGroups.1 hI
  refine M.mem_cuspGroups.2 ⟨s • V, M.C.smul_mem_places hV s, by rwa [M.C.comap_smul], ?_⟩
  have : M.C.inertiaGroup (s • V) = (M.C.inertiaGroup V).map (MulAut.conj s).toMonoidHom :=
    Subgroup.ext fun t => by rw [Subgroup.mem_map_equiv]; exact M.C.mem_inertia_smul s t
  rw [this, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (Subgroup.map · _) (MonoidHom.ext (by simp))

variable [CharZero k] {C : Over (Spec (.of k))}

theorem isGroupOfCurve_of_comparison (hC : IsSmoothCurve C) {G : GenericPoint C M.C} {ξ : SectionsAndComplements.GeomPoint C}
    (P : Comparison G ξ) {θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k} (hθ : ∀ y, P.ι (θ y) = M.θ y) :
    IsGroupOfCurve p X θ C := by
  obtain ⟨f, hf⟩ := exists_descent P M.f M.continuous (P.ker.le.trans M.kernel_le_ker)
  have hmap : M.C.geometric.map (f.toMonoidHom.comp P.φ) = X.Δ := hf ▸ M.map
  refine ⟨hC.smooth, hC.separated, hC.quasiCompact, hC.connected, ξ, f, M.C.geometric.map P.φ,
    P.surjective.forall.2 fun s σ h y => P.ι.injective ?_, Set.ext_iff.1 (setOf_above_one P).symm,
    (Set.image_comp f P.φ _).symm.trans (congrArg SetLike.coe hmap),
    (forall_eq_one_iff P f.toMonoidHom).2 (hf ▸ M.eq_one_iff),
    .trans ?_ (image_cuspidalInertia P cuspidalInertiaEq hC f.toMonoidHom).symm⟩
  · change P.ι (θ (X.proj (f.toMonoidHom.comp P.φ s) y)) = P.ι (σ (θ y))
    rw [← (P.above_iff s σ).1 h, hθ, hθ, hf, M.proj_apply]
  · rw [hf, M.cuspGroups]

theorem isGroupOfCurve (hX : PermutesCuspGroups X) (hC : IsSmoothCurve C) (G : GenericPoint C M.C)
    (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) : IsGroupOfCurve p X θ C := by
  obtain ⟨⟨ξ⟩, hP⟩ := comparisonExists k C M.C G hC
  obtain ⟨P⟩ := hP ξ
  obtain ⟨e, he⟩ := M.exists_conj hX (P.ι.toRingHom.comp θ.toRingHom) fun x =>
    (congrArg P.ι ((θ.commutes x).trans (IsScalarTower.algebraMap_apply K k _ x))).trans (P.ι.commutes _)
  exact (M.conj hX e).isGroupOfCurve_of_comparison hC P fun y => (he y).symm

end PuncturedModel

variable {θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k} {C : Over (Spec (.of k))}

theorem isSmoothCurve (h : IsGroupOfCurve p X θ C) : IsSmoothCurve C := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

variable [CharZero k]

theorem exists_puncturedModel (h : IsGroupOfCurve p X θ C) :
    ∃ M : PuncturedModel p X k, Nonempty (GenericPoint C M.C) := by
  have hC := isSmoothCurve h
  obtain ⟨-, -, -, -, ξ, f, Γ, hθ, hΓ, hmap, hker, hc⟩ := h
  obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve k C hC
  obtain ⟨P⟩ := (comparisonExists k C D G hC).2 ξ
  obtain rfl : Γ = D.geometric.map P.φ := SetLike.coe_injective ((Set.ext hΓ).trans (setOf_above_one P))
  exact ⟨{
    C := D
    θ := P.ι.toRingHom.comp θ.toRingHom
    θ_algebraMap x := (congrArg P.ι ((θ.commutes x).trans
      (IsScalarTower.algebraMap_apply K k _ x))).trans (P.ι.commutes _)
    f := f.toMonoidHom.comp P.φ
    continuous := f.continuous.comp P.continuous
    proj_apply s y := (congrArg P.ι (hθ _ _ ((above_iff_restrict P).2 rfl) y)).trans (restrict_apply P.ι s _)
    map := SetLike.coe_injective ((Set.image_comp f P.φ _).trans hmap)
    eq_one_iff := (forall_eq_one_iff P f.toMonoidHom).1 hker
    cuspGroups := SetLike.coe_injective.image_injective
      (hc.trans (image_cuspidalInertia P cuspidalInertiaEq hC f.toMonoidHom)) }, ⟨G⟩⟩

theorem exists_isGroupOfCurve_iff : (∃ (θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) (C : _),
    IsGroupOfCurve p X θ C) ↔ Nonempty (PuncturedModel p X k) := by
  refine ⟨fun ⟨_, _, h⟩ => (exists_puncturedModel h).nonempty, fun ⟨M⟩ => ?_⟩
  obtain ⟨C, hC, ⟨G⟩⟩ := curveOfField k M.C
  obtain ⟨⟨ξ⟩, hP⟩ := comparisonExists k C M.C G hC
  obtain ⟨P⟩ := hP ξ
  obtain ⟨θ, hθ⟩ := exists_factor P.ι M.θ M.θ_algebraMap
  exact ⟨θ, C, M.isGroupOfCurve_of_comparison hC P hθ⟩

theorem isGroupOfCurve_iff (hX : PermutesCuspGroups X) :
    (∃ C, IsGroupOfCurve p X θ C) ↔ Nonempty (PuncturedModel p X k) :=
  ⟨fun ⟨_, h⟩ => (exists_puncturedModel h).nonempty,
    fun ⟨M⟩ => (curveOfField k M.C).imp fun _ ⟨hC, ⟨G⟩⟩ => M.isGroupOfCurve hX hC G θ⟩

theorem isPuncturedCurve_iff [CharZero K] : IsPuncturedCurve p X ↔ Nonempty (PuncturedModel p X K) :=
  ⟨fun ⟨_, h⟩ => (exists_puncturedModel h).nonempty, fun ⟨M⟩ => (isGroupOfCurve_iff M.permutesCuspGroups).2 ⟨M⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Cusps
