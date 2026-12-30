import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Comultiplication
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistAtInf
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type} [CommRing R] [IsCNL R] [PComplete p R]

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem small_inv {η : G →* Rˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (g : G) : (η⁻¹ g).1 - 1 ∈ maximalIdeal R := by
  have : (η⁻¹ g).1 - 1 = -((η g)⁻¹ : Rˣ).1 * ((η g).1 - 1) := by
    rw [MonoidHom.inv_apply]; rw [neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
  rw [this]; exact Ideal.mul_mem_left _ _ (hη g)

theorem tw_inv {η : G →* Rˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (a : MC.𝔸 R G) : MC.tw η⁻¹ (MC.tw η a) = a := by
  have s := MC.Det.tw_spec hη
  have s' := MC.Det.tw_spec (small_inv hη)
  refine Edge.iwasawa_hom_ext (maximalIdeal (𝕆 R)) (PComplete.mem_maximalIdeal p _) (F := (MC.tw η⁻¹).comp (MC.tw η)) (F' := .id _)
    (fun g => by simp) (fun r => by simp [s.1, s'.1]) (fun g => ?_) a
  rw [RingHom.comp_apply, RingHom.id_apply, s.2.1, map_mul, s'.2.1]
  erw [s'.1]
  rw [← mul_assoc, ← map_mul, ← map_mul, MonoidHom.inv_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one, one_mul]

theorem tw_local {η : G →* Rˣ} (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) : IsLocalHom (MC.tw η) :=
  ⟨fun a h => by simpa only [tw_inv hη] using h.map (MC.tw η⁻¹)⟩
end

section
variable [Fact (7 ≤ p)] {𝒯 : Torus K}

theorem alg_le : maximalIdeal R ≤ (maximalIdeal (MC.𝔸 R 𝒯.G)).comap (algebraMap R _) := fun a ha => by
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  intro u
  apply (mem_maximalIdeal _).1 ha
  have := u.map (aug (𝕆 R) 𝒯.G)
  rw [IsScalarTower.algebraMap_apply R (𝕆 R) (MC.𝔸 R 𝒯.G), AlgHom.commutes, Algebra.algebraMap_self_apply] at this
  exact (isUnit_map_iff (algebraMap R (𝕆 R)) a).1 this

theorem tw_atInf (m : Two.Maps 𝒯.E R 𝒯.d) {Y : Type} [TopologicalSpace Y] {μ : Set Y → 𝒯.E.𝔸 R} (d : Kron.IsDist .univ μ) {φ : Y → R}
    (c : EF.Op.IsCont (maximalIdeal R) φ) {z : Y → Kˣ} (cz : Continuous z) (η : 𝒯.G →* Rˣ) (hη : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) :
    MC.tw η (𝒯.atInf m μ φ z) = 𝒯.atInf m μ (fun y => ((η (𝒯.S.π (z y)))⁻¹ : Rˣ).1 * φ y) z := by
  have : IsCNL (MC.𝔸 R 𝒯.G) := {}
  have := tw_local hη
  have s := MC.Det.tw_spec hη
  have cf : EF.Op.IsCont (maximalIdeal (MC.𝔸 R 𝒯.G)) fun y => of (𝕆 R) (𝒯.S.π (z y))⁻¹ * algebraMap (𝕆 R) _ (algebraMap R _ (φ y)) := by
    have h := ContinuationRules.isCont_twist (𝒯 := 𝒯) (c.map (algebraMap R (MC.𝔸 R 𝒯.G)) alg_le) (univChar (𝕆 R) 𝒯.G) (ContinuationRules.of_mem (R := 𝕆 R)) cz
    convert h using 2 with y
    rw [← IsScalarTower.algebraMap_apply]; rfl
  rw [ContinuationRules.atInf_eq, ContinuationRules.atInf_eq, EF.Op.map_adic (ContinuationRules.dist_map d _) cf (MC.tw η) fun a h => Ideal.mem_comap.2 (map_nonunit (MC.tw η) a h)]
  congr 1
  · funext U; simp only [RingHom.comp_apply]; exact s.1 _
  · funext y
    rw [map_mul, s.2.1]
    erw [s.1]
    rw [map_inv, map_mul, map_mul, ← mul_assoc, mul_comm (algebraMap (𝕆 R) _ _) (of _ _), mul_assoc]
end

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistAtInf
