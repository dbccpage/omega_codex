import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.GaloisRestriction

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionFixedFields

open ConstantExtensionRestriction

theorem fixes_adjoin {K L : Type} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (s : Set L)
    (hs : ∀ z ∈ s, σ z = z) : ∀ x ∈ IntermediateField.adjoin K s, σ x = x := by
  have hle : IntermediateField.adjoin K s ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    have hst : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) z :=
      (Subgroup.zpowers_le).mpr (hs z hz)
    intro τ hτ
    exact hst hτ
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hx) σ (Subgroup.mem_zpowers σ)

variable {F1 A1 F A : Type} [Field F1] [Field A1] [Algebra F1 A1] [Field F] [Field A]
  [Algebra F A] [Algebra F1 F] [Algebra F1 A] [IsScalarTower F1 F A]
  (j : A1 →ₐ[F1] A) (M1 : IntermediateField F1 A1) (M : IntermediateField F A)
  (hjM : ∀ y ∈ M1, j y ∈ M)

theorem top_adjoin (hM : (M : Set A) ⊆ IntermediateField.adjoin F (j '' (M1 : Set A1))) (x : M) :
    x ∈ IntermediateField.adjoin F (Set.range (iota j M1 M hjM)) := by
  have h1 : (x : A) ∈ (IntermediateField.adjoin F (Set.range (iota j M1 M hjM))).map M.val := by
    rw [IntermediateField.adjoin_map]
    have : (M.val '' Set.range (iota j M1 M hjM)) = j '' (M1 : Set A1) := by
      ext a; constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [this]
    exact hM x.2
  obtain ⟨x', hx', hxx⟩ := h1
  have : x' = x := Subtype.ext hxx
  rw [← this]; exact hx'

theorem iota_inj : Function.Injective (iota j M1 M hjM) := (iota j M1 M hjM).injective

theorem galois_apply_iota_eq_iota_rh [Normal F1 M1] (g : M ≃ₐ[F] M) (y : M1) :
    g (iota j M1 M hjM y) = iota j M1 M hjM (rh j M1 M hjM g y) :=
  Subtype.ext (galois_apply_eq_map_restriction_rh j M1 M hjM g y)

theorem galoisRestriction_injective [Normal F1 M1] (hM : (M : Set A) ⊆ IntermediateField.adjoin F (j '' (M1 : Set A1))) :
    Function.Injective (rh j M1 M hjM) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply AlgEquiv.ext; intro x
  refine fixes_adjoin g _ ?_ x (top_adjoin j M1 M hjM hM x)
  rintro _ ⟨y, rfl⟩
  rw [galois_apply_iota_eq_iota_rh, hg]; rfl


theorem continuous_galoisRestriction [IsGalois F1 M1] [Algebra.IsIntegral F M] : Continuous (rh j M1 M hjM) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E1, hE1, hsub⟩ := (krullTopology_mem_nhds_one_iff F1 M1 U).mp hU
  let b := Module.finBasis F1 E1
  let s : Set M := Set.range (fun i => iota j M1 M hjM (b i : M1))
  have hfin : Finite s := Set.finite_range _ |>.to_subtype
  have hint : ∀ x ∈ s, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have hfd : FiniteDimensional F (IntermediateField.adjoin F s) :=
    IntermediateField.finiteDimensional_adjoin hint
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.adjoin F s, hfd, ?_⟩
  intro g hg
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hb : ∀ i, rh j M1 M hjM g (b i : M1) = (b i : M1) := by
    intro i
    apply iota_inj j M1 M hjM
    rw [← galois_apply_iota_eq_iota_rh]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
      (IntermediateField.subset_adjoin F s ⟨i, rfl⟩)
  have hy' : (⟨y, hy⟩ : E1) = ∑ i, (b.repr ⟨y, hy⟩ i) • b i := (b.sum_repr _).symm
  have hy'' : y = ∑ i, (b.repr ⟨y, hy⟩ i) • (b i : M1) := by
    have := congrArg Subtype.val hy'
    rw [AddSubmonoidClass.coe_finset_sum] at this
    simpa only [SetLike.val_smul] using this
  show (rh j M1 M hjM g) y = y
  rw [hy'', map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, hb i]

theorem restriction_rh_surjective [IsGalois F1 M1] [IsGalois F M]
    (hLD : ∀ y : M1, j (y : A1) ∈ Set.range (algebraMap F A) → (y : A1) ∈ Set.range (algebraMap F1 A1)) :
    Function.Surjective (rh j M1 M hjM) := by
  haveI := krullTopology_t2 (K := F1) (L := M1)
  have hc := continuous_galoisRestriction j M1 M hjM
  have hcl : IsClosed ((rh j M1 M hjM).range : Set (M1 ≃ₐ[F1] M1)) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hc).isClosed
  let R : ClosedSubgroup (M1 ≃ₐ[F1] M1) := ⟨(rh j M1 M hjM).range, hcl⟩
  have hfix : IntermediateField.fixedField R.toSubgroup = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    have hz : ∀ g : M ≃ₐ[F] M, g (iota j M1 M hjM y) = iota j M1 M hjM y := by
      intro g
      rw [galois_apply_iota_eq_iota_rh]
      congr 1
      exact (IntermediateField.mem_fixedField_iff _ _).mp hy _ ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (iota j M1 M hjM y)).mpr hz
    have : j (y : A1) ∈ Set.range (algebraMap F A) := ⟨c, congrArg Subtype.val hc⟩
    obtain ⟨c1, hc1⟩ := hLD y this
    rw [IntermediateField.mem_bot]
    exact ⟨c1, Subtype.ext hc1⟩
  have h2 := InfiniteGalois.fixingSubgroup_fixedField R
  rw [hfix, IntermediateField.fixingSubgroup_bot] at h2
  intro σ
  have : σ ∈ R.toSubgroup := h2 ▸ Subgroup.mem_top σ
  exact this

def galoisRestrictionMulEquiv [IsGalois F1 M1] [IsGalois F M]
    (hM : (M : Set A) ⊆ IntermediateField.adjoin F (j '' (M1 : Set A1)))
    (hLD : ∀ y : M1, j (y : A1) ∈ Set.range (algebraMap F A) → (y : A1) ∈ Set.range (algebraMap F1 A1)) :
    (M ≃ₐ[F] M) ≃* (M1 ≃ₐ[F1] M1) :=
  MulEquiv.ofBijective (rh j M1 M hjM) ⟨galoisRestriction_injective j M1 M hjM hM, restriction_rh_surjective j M1 M hjM hLD⟩

theorem galoisRestrictionMulEquiv_apply [IsGalois F1 M1] [IsGalois F M]
    (hM : (M : Set A) ⊆ IntermediateField.adjoin F (j '' (M1 : Set A1)))
    (hLD : ∀ y : M1, j (y : A1) ∈ Set.range (algebraMap F A) → (y : A1) ∈ Set.range (algebraMap F1 A1))
    (g : M ≃ₐ[F] M) : galoisRestrictionMulEquiv j M1 M hjM hM hLD g = rh j M1 M hjM g := rfl

theorem continuous_galoisRestrictionMulEquiv [IsGalois F1 M1] [IsGalois F M]
    (hM : (M : Set A) ⊆ IntermediateField.adjoin F (j '' (M1 : Set A1)))
    (hLD : ∀ y : M1, j (y : A1) ∈ Set.range (algebraMap F A) → (y : A1) ∈ Set.range (algebraMap F1 A1)) :
    Continuous (galoisRestrictionMulEquiv j M1 M hjM hM hLD) ∧ Continuous (galoisRestrictionMulEquiv j M1 M hjM hM hLD).symm := by
  haveI := krullTopology_t2 (K := F1) (L := M1)
  have hc : Continuous (galoisRestrictionMulEquiv j M1 M hjM hM hLD).toEquiv := continuous_galoisRestriction j M1 M hjM
  exact ⟨hc, (hc.homeoOfEquivCompactToT2).symm.continuous⟩

theorem fixedField_comap_rh_eq_adjoin_image [IsGalois F1 M1] [IsGalois F M] (H1 : Subgroup (M1 ≃ₐ[F1] M1))
    (hH1 : IsClosed (H1 : Set (M1 ≃ₐ[F1] M1))) :
    IntermediateField.fixedField (H1.comap (rh j M1 M hjM)) =
      IntermediateField.adjoin F (iota j M1 M hjM '' (IntermediateField.fixedField H1 : Set M1)) := by
  apply le_antisymm
  · set N := IntermediateField.adjoin F (iota j M1 M hjM '' (IntermediateField.fixedField H1 : Set M1))
    have hsub : N.fixingSubgroup ≤ H1.comap (rh j M1 M hjM) := by
      intro g hg
      rw [Subgroup.mem_comap]
      have h3 := InfiniteGalois.fixingSubgroup_fixedField ⟨H1, hH1⟩
      have : rh j M1 M hjM g ∈ (IntermediateField.fixedField H1).fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        apply iota_inj j M1 M hjM
        rw [← galois_apply_iota_eq_iota_rh]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg _
          (IntermediateField.subset_adjoin F _ ⟨y, hy, rfl⟩)
      rw [h3] at this
      exact this
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup N]
    rw [IntermediateField.mem_fixedField_iff] at hx ⊢
    intro g hg
    exact hx g (hsub hg)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro g hg
    rw [galois_apply_iota_eq_iota_rh]
    congr 1
    exact (IntermediateField.mem_fixedField_iff _ _).mp hy _ hg

end ConstantExtensionFixedFields
end G
end PadicSections
