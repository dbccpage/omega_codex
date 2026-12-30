import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AbelianLayerFibre.FibreIndex

noncomputable section

namespace PadicSections
namespace G

namespace GrdOne2GenResGal

variable {L T : Type} [Field L] [Field T] [Algebra L T]

abbrev alg {N N0 : IntermediateField L T} (hle : N ≤ N0) : Algebra N N0 :=
  (IntermediateField.inclusion hle).toRingHom.toAlgebra

def res {N N0 : IntermediateField L T} (hle : N ≤ N0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0) :
    letI := alg hle
    N.fixingSubgroup →* (N0 ≃ₐ[N] N0) :=
  letI := alg hle
  { toFun := fun σ =>
      { toFun := fun x => ⟨σ.1 x, hst σ.1 σ.2 x x.2⟩
        invFun := fun x => ⟨σ.1⁻¹ x, hst σ.1⁻¹ (inv_mem σ.2) x x.2⟩
        left_inv := fun x => Subtype.ext (AlgEquiv.symm_apply_apply σ.1 (x : T))
        right_inv := fun x => Subtype.ext (AlgEquiv.apply_symm_apply σ.1 (x : T))
        map_mul' := fun x y => Subtype.ext (map_mul σ.1 (x : T) y)
        map_add' := fun x y => Subtype.ext (map_add σ.1 (x : T) y)
        commutes' := fun c => Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 σ.2 c c.2) }
    map_one' := by ext; rfl
    map_mul' := fun _ _ => by ext; rfl }

theorem res_apply {N N0 : IntermediateField L T} (hle : N ≤ N0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0) (σ : N.fixingSubgroup) (x : N0) :
    letI := alg hle
    ((res hle hst σ x : N0) : T) = σ.1 x := rfl

theorem res_surj [IsGalois L T] {N N0 : IntermediateField L T} (hle : N ≤ N0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0) :
    letI := alg hle
    Function.Surjective (res hle hst) := by
  letI := alg hle
  intro τ
  have : IsScalarTower N N0 T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsGalois N T := IsGalois.tower_top_of_isGalois L N T
  let σ' : T ≃ₐ[N] T := τ.liftNormal T
  refine ⟨⟨σ'.restrictScalars L, ?_⟩, ?_⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ'.commutes ⟨x, hx⟩
  · ext x
    exact AlgEquiv.liftNormal_commutes τ T x

theorem res_ker [IsGalois L T] {N : IntermediateField L T} {H0 : Subgroup (T ≃ₐ[L] T)}
    (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T)))
    (hle : N ≤ IntermediateField.fixedField H0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ IntermediateField.fixedField H0,
      σ y ∈ IntermediateField.fixedField H0) :
    (res hle hst).ker = H0.subgroupOf N.fixingSubgroup := by
  letI := alg hle
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have hfix := InfiniteGalois.fixingSubgroup_fixedField (⟨H0, hcl⟩ : ClosedSubgroup (T ≃ₐ[L] T))
  constructor
  · intro h
    have : σ.1 ∈ (IntermediateField.fixedField H0).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := congrArg (fun τ => ((τ ⟨x, hx⟩ : IntermediateField.fixedField H0) : T)) h
      exact this
    rw [hfix] at this
    exact this
  · intro h
    ext x
    exact (IntermediateField.mem_fixedField_iff _ _).1 x.2 σ.1 h

theorem galois [IsGalois L T] {N N0 : IntermediateField L T} (hle : N ≤ N0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ N0, σ y ∈ N0) [FiniteDimensional L N0] :
    letI := alg hle
    FiniteDimensional N N0 ∧ IsGalois N N0 := by
  letI := alg hle
  have : IsScalarTower L N N0 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfd : FiniteDimensional N N0 := Module.Finite.of_restrictScalars_finite L N N0
  refine ⟨hfd, IsGalois.of_fixedField_eq_bot _ _ ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [IntermediateField.mem_bot]
  have hxT : (x : T) ∈ N := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have := (IntermediateField.mem_fixedField_iff _ _).1 hx (res hle hst ⟨σ, hσ⟩) (Subgroup.mem_top _)
    exact congrArg Subtype.val this
  exact ⟨⟨x, hxT⟩, Subtype.ext rfl⟩

theorem comm [IsGalois L T] {N : IntermediateField L T} {H0 : Subgroup (T ≃ₐ[L] T)}
    (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T)))
    (hcomm : ∀ a ∈ N.fixingSubgroup, ∀ b ∈ N.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ H0)
    (hle : N ≤ IntermediateField.fixedField H0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ IntermediateField.fixedField H0,
      σ y ∈ IntermediateField.fixedField H0) :
    letI := alg hle
    ∀ τ₁ τ₂ : IntermediateField.fixedField H0 ≃ₐ[N] IntermediateField.fixedField H0,
      τ₁ * τ₂ = τ₂ * τ₁ := by
  letI := alg hle
  intro τ₁ τ₂
  obtain ⟨σ₁, rfl⟩ := res_surj hle hst τ₁
  obtain ⟨σ₂, rfl⟩ := res_surj hle hst τ₂
  rw [← map_mul, ← map_mul, MonoidHom.eq_iff, res_ker hcl hle hst, Subgroup.mem_subgroupOf]
  have h := hcomm _ (inv_mem σ₁.2) _ (inv_mem σ₂.2)
  convert h using 1
  push_cast
  group

theorem pow [IsGalois L T] {N : IntermediateField L T} {H0 : Subgroup (T ≃ₐ[L] T)} {l : ℕ}
    (hcl : IsClosed (H0 : Set (T ≃ₐ[L] T)))
    (hpow : ∀ a ∈ N.fixingSubgroup, a ^ l ∈ H0)
    (hle : N ≤ IntermediateField.fixedField H0)
    (hst : ∀ σ ∈ N.fixingSubgroup, ∀ y ∈ IntermediateField.fixedField H0,
      σ y ∈ IntermediateField.fixedField H0) :
    letI := alg hle
    ∀ τ : IntermediateField.fixedField H0 ≃ₐ[N] IntermediateField.fixedField H0, τ ^ l = 1 := by
  letI := alg hle
  intro τ
  obtain ⟨σ, rfl⟩ := res_surj hle hst τ
  rw [← map_pow, ← MonoidHom.mem_ker, res_ker hcl hle hst, Subgroup.mem_subgroupOf]
  push_cast
  exact hpow _ σ.2

end GrdOne2GenResGal

end G
end PadicSections
