import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticCharacters.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.ArithmeticCharacterExtension
open ArtinGalois.Fam ArtinGalois.Fam.ArithmeticCharacterExtension
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

variable {B : Base} {D : Datum B}

theorem compactW (D : Datum B) : CompactSpace (WeightGroup D) := by
  haveI : ∀ v : D.P, CompactSpace (v.1.adicCompletionIntegers D.F) := fun v => by
    have e : (v.1.adicCompletionIntegers D.F : Set (v.1.adicCompletion D.F)) = {x | ‖x‖ ≤ 1} :=
      Set.ext fun x => SymplecticTransfer.mem_int_iff x
    exact isCompact_iff_compactSpace.1 (e ▸ SymplecticTransfer.isCompact_int v.1)
  infer_instance

theorem surjective_nsmul_additive_units (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective fun a : Additive (Ql p)ˣ => n • a := fun b => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul b : (Ql p)ˣ) : Ql p) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact (Additive.toMul b).ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    show Additive.ofMul ((Units.mk0 z hz0) ^ n) = b
    rw [← Additive.toMul_symm_eq, Equiv.symm_apply_eq]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])

@[instance_reducible] noncomputable def divisibleByAdditiveUnits (p : ℕ) [Fact p.Prime] : DivisibleBy (Additive (Ql p)ˣ) ℤ :=
  letI : DivisibleBy (Additive (Ql p)ˣ) ℕ := divisibleByOfSMulRightSurj (Additive (Ql p)ˣ) ℕ (fun hn => surjective_nsmul_additive_units p hn)
  AddGroup.divisibleByIntOfDivisibleByNat (Additive (Ql p)ˣ)

theorem pExt : WeightCharacterExtends := by
  intro B D A j hj hinj hfi μ hμ
  haveI := compactW D
  let H : Subgroup A.Wax := j.range
  have hHc : IsClosed (H : Set A.Wax) := (hj.isClosedEmbedding hinj).isClosed_range
  have hHo : IsOpen (H : Set A.Wax) := H.isOpen_of_isClosed_of_finiteIndex hHc
  let φ : WeightGroup D ≃* H := MonoidHom.ofInjective hinj
  have hφc : Continuous φ := hj.subtype_mk _
  let e : WeightGroup D ≃ₜ H := hφc.homeoOfEquivCompactToT2 (f := φ.toEquiv)
  let ν : H →* (Ql B.p)ˣ := μ.comp φ.symm.toMonoidHom
  have hνc : Continuous fun h : H => (ν h : Ql B.p) := hμ.comp e.symm.continuous
  letI := divisibleByAdditiveUnits B.p
  obtain ⟨g, hg⟩ := Module.Baer.extension_property_addMonoidHom (Module.Baer.of_divisible (Additive (Ql B.p)ˣ))
    (MonoidHom.toAdditive H.subtype) Subtype.val_injective (MonoidHom.toAdditive ν)
  let η : A.Wax →* (Ql B.p)ˣ := MonoidHom.toAdditive.symm g
  have hηH : ∀ h : H, η h = ν h := fun h => by
    have := DFunLike.congr_fun hg (Additive.ofMul h)
    exact this
  refine ⟨η, ?_, ?_⟩
  · let f : A.Wax → Ql B.p := fun g => (η g : Ql B.p)
    have hon : ContinuousOn f H := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (H : Set A.Wax).domRestrict f = fun h : H => (ν h : Ql B.p) := funext fun h => by
        show (η h : Ql B.p) = (ν h : Ql B.p)
        rw [hηH]
      rw [e]; exact hνc
    have h1 : ContinuousAt f 1 := hon.continuousAt (hHo.mem_nhds H.one_mem)
    refine continuous_iff_continuousAt.2 fun x => ?_
    have e : f = fun g => (η x : Ql B.p) * f (x⁻¹ * g) := funext fun g => by
      show (η g : Ql B.p) = (η x : Ql B.p) * (η (x⁻¹ * g) : Ql B.p)
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    show ContinuousAt f x
    rw [e]
    have h2 : ContinuousAt (fun g => f (x⁻¹ * g)) x :=
      ContinuousAt.comp_of_eq (g := f) (f := fun g => x⁻¹ * g) h1 (continuousAt_const.mul continuousAt_id)
        (inv_mul_cancel x)
    exact continuousAt_const.mul h2
  · refine MonoidHom.ext fun x => ?_
    have h2 := hηH (φ x)
    have h3 : ((φ x : H) : A.Wax) = j x := MonoidHom.ofInjective_apply hinj
    rw [h3] at h2
    rw [MonoidHom.comp_apply, h2]
    show μ (φ.symm (φ x)) = μ x
    rw [MulEquiv.symm_apply_apply]

end ArtinGaloisProofs.ArithmeticCharacterExtension
