import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GroupStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.FixedField

noncomputable section

namespace PadicSections
namespace G
namespace GeometricGroupComap

open IntermediateField HE

variable {F : Type} [Field F]

def toG (p : ℕ) : (Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) →* GK (RatFunc F) :=
  AlgEquiv.restrictScalarsHom (RatFunc F)

theorem toG_apply (p : ℕ) (σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) (x) :
    toG p σ x = σ x := rfl

theorem toG_mem (p : ℕ) (σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) :
    toG p σ ∈ (kz (F := F) p).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact σ.commutes ⟨x, hx⟩

def fixingSubgroupToAlgEquiv (p : ℕ) (g : (kz (F := F) p).fixingSubgroup) :
    Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F) :=
  AlgEquiv.ofRingEquiv (f := (g : GK (RatFunc F)).toRingEquiv) fun x =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2 x x.2

theorem fixingSubgroupToAlgEquiv_apply (p : ℕ) (g : (kz (F := F) p).fixingSubgroup) (x) :
    fixingSubgroupToAlgEquiv p g x = (g : GK (RatFunc F)) x := rfl

def fromHom (p : ℕ) : (kz (F := F) p).fixingSubgroup →* (Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) where
  toFun := fixingSubgroupToAlgEquiv p
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

theorem toG_fixingSubgroupToAlgEquiv (p : ℕ) (g : (kz (F := F) p).fixingSubgroup) : toG p (fixingSubgroupToAlgEquiv p g) = g := by
  ext; rfl

theorem fixingSubgroupToAlgEquiv_toG (p : ℕ) (σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F)) :
    fixingSubgroupToAlgEquiv p ⟨toG p σ, toG_mem p σ⟩ = σ := by
  ext; rfl

theorem comap_normal (p : ℕ) (N : Subgroup (GK (RatFunc F)))
    [hN : (N.subgroupOf (kz (F := F) p).fixingSubgroup).Normal] : (N.comap (toG (F := F) p)).Normal := by
  refine ⟨fun n hn σ => ?_⟩
  have h := hN.conj_mem ⟨toG p n, toG_mem p n⟩ (by rw [Subgroup.mem_subgroupOf]; exact hn)
    ⟨toG p σ, toG_mem p σ⟩
  rw [Subgroup.mem_subgroupOf] at h
  rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
  simpa using h

theorem finite_fix (p : ℕ) (N : Subgroup (GK (RatFunc F))) (U : Set (GK (RatFunc F)))
    (hUo : IsOpen U) (h1 : (1 : GK (RatFunc F)) ∈ U)
    (hU : ∀ g ∈ U, g ∈ (kz (F := F) p).fixingSubgroup → g ∈ N) :
    ∃ S : Set (Cl (RatFunc F)), S.Finite ∧
      ∀ σ : Cl (RatFunc F) ≃ₐ[kz (F := F) p] Cl (RatFunc F), (∀ s ∈ S, σ s = s) →
        σ ∈ N.comap (toG (F := F) p) := by
  obtain ⟨E0, hfd, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff (RatFunc F) (Cl (RatFunc F)) U).mp (hUo.mem_nhds h1)
  let b := Module.finBasis (RatFunc F) E0
  refine ⟨Set.range (fun i => (b i : Cl (RatFunc F))), Set.finite_range _, fun σ hσ => ?_⟩
  rw [Subgroup.mem_comap]
  apply hU _ _ (toG_mem p σ)
  apply hsub
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have hlin : ((toG p σ).toLinearMap ∘ₗ E0.val.toLinearMap) = E0.val.toLinearMap :=
    b.ext fun i => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        AlgEquiv.toLinearMap_apply, toG_apply]
      exact hσ _ ⟨i, rfl⟩
  intro x hx
  have := LinearMap.congr_fun hlin ⟨x, hx⟩
  simpa using this

end GeometricGroupComap
end G
end PadicSections
