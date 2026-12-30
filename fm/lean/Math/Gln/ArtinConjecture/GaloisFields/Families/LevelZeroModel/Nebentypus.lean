import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroModel.CoefficientChange
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section neb
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {χ : Arith D} {f : LevelWeightDiamondAlgebra D c n →+* Ql B.p}

def auxiliaryNebentypusChar (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) : DiamondGroupModPow D n →* (Ql B.p)ˣ :=
  (Units.map f.toMonoidHom).comp (MonoidHom.toHomUnits (M := LevelWeightDiamondAlgebra D c n) (MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))

theorem invNebentypusAtWeightPoint_eq (hE : EvS χ n f) (u : FiniteAdelicGL₁₁ D) :
    invNebentypusAtWeightPoint f u = χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusChar f (logLowerBlockDet D n u)⁻¹ := by
  unfold invNebentypusAtWeightPoint
  rw [map_mul]
  congr 1
  exact Units.ext (hE.1.2.1 _)

set_option maxHeartbeats 800000 in
theorem invNebentypusAtWeightPoint_hom (hfin : IsOfFinOrder χ.μ) (hE : EvS χ n f) :
    ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v := by
  obtain ⟨c0, hc⟩ := ArtinGaloisProofs.NebentypusLocalLevels.mu_hom (n := n) hfin
  refine ⟨max c0 1, fun cc hcc => ?_⟩
  have hcc1 : 1 ≤ cc := le_of_max_le_right hcc
  refine ⟨hcc1, fun u hu v hv => ?_⟩
  have e1 := hc cc (le_of_max_le_left hcc) u hu v hv
  have e2 := (ArtinGalois.Fam.logDetIsHomomorphism_holds B D n cc hcc1).2 u hu v hv
  calc invNebentypusAtWeightPoint f (u * v) = χ.μ (normDetCharacter D (u * v))⁻¹ * auxiliaryNebentypusChar f (logLowerBlockDet D n (u * v))⁻¹ := invNebentypusAtWeightPoint_eq hE _
    _ = (χ.μ (normDetCharacter D u) * χ.μ (normDetCharacter D v))⁻¹ * auxiliaryNebentypusChar f (logLowerBlockDet D n u * logLowerBlockDet D n v)⁻¹ := by rw [map_inv, e1, e2]
    _ = (χ.μ (normDetCharacter D u)⁻¹ * auxiliaryNebentypusChar f (logLowerBlockDet D n u)⁻¹) * (χ.μ (normDetCharacter D v)⁻¹ * auxiliaryNebentypusChar f (logLowerBlockDet D n v)⁻¹) := by
        rw [mul_inv, mul_inv, map_mul, map_inv χ.μ (normDetCharacter D u), map_inv χ.μ (normDetCharacter D v)]
        exact mul_mul_mul_comm _ _ _ _
    _ = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v := by rw [← invNebentypusAtWeightPoint_eq hE, ← invNebentypusAtWeightPoint_eq hE]
end neb

namespace mod
theorem rangeToQuotientHom_rangeRestrict_eq_mk {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p)
    (I : ℕ → Ideal f.range) (m : ℕ) (y : LevelWeightDiamondAlgebra D c n) :
    rangeToQuotientHom f I m (f.rangeRestrict y) = Ideal.Quotient.mk (aG f I m) y := by
  unfold rangeToQuotientHom
  rw [RingHom.comp_apply]
  apply (levelQuotientEquiv₂ f I m).injective
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  simp only [levelQuotientEquiv₂]
  exact (Ideal.quotientMap_mk (f := f.rangeRestrict) (H := le_rfl) (x := y)).symm


set_option maxHeartbeats 800000 in
theorem modG_of_opHyp (hOps : OpsIn2) {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p) (hyp226 : D.Neat)
    (hle : ∀ a : f.range, ‖(a : Ql B.p)‖ ≤ 1) (hunit : ∀ a : f.range, ‖(a : Ql B.p)‖ = 1 → IsUnit a)
    (hneb : ∃ c0, ∀ cc ≥ c0, 1 ≤ cc ∧ ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      invNebentypusAtWeightPoint f (u * v) = invNebentypusAtWeightPoint f u * invNebentypusAtWeightPoint f v) (I : ℕ → Ideal f.range)
    (hI : ∀ (m : ℕ) (a : f.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    (hunif : ∃ c1 : ℕ, ∀ m cc, c1 ≤ cc → OpHyp D c W0 n (aG f I m) cc)
    (hOc : ∀ o : c.O, f (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o) = algebraMap c.O (Ql B.p) o) : ModG W0 n f I := by
  unfold ModG
  intro πU hπ
  obtain ⟨c1, hc1⟩ := ArtinGaloisProofs.FiniteModelCoefficientChange.OperatorCoefficientCommute.operatorsOverRange_of_opHyp hOps W0 f hyp226 hle hunit hneb I hI hunif hOc πU hπ
  refine ⟨c1, fun cc hcc o => ?_⟩
  obtain ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, exists_place_above₆, hQ⟩ := hc1 cc hcc o
  refine ⟨rkZ, dZ, hdd, uZ, nZ, tZ, huZ, hnZ, htZ, hb, hh, ?_, hQ⟩
  intro m ψT ψU ψP ψM hpsi
  exact exists_place_above₆ (LevelWeightDiamondAlgebra D c n ⧸ aG f I m) (rangeToQuotientHom f I m)
    (fun o => by rw [rangeToQuotientHom_rangeRestrict_eq_mk]; rfl)
    (fun u => inverseNebentypus D c n (aG f I m) u)
    (fun u => by
      apply Units.ext
      simp only [Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [rangeToQuotientHom_rangeRestrict_eq_mk]; rfl)
    (positiveMonoidAction D c W0 n (aG f I m))
    (fun x => by unfold positiveMonoidAction; rw [rangeToQuotientHom_rangeRestrict_eq_mk]; rfl)
    ψT ψU ψP ψM hpsi
end mod
end ArtinGaloisProofs.FiniteModelCoefficientChange
