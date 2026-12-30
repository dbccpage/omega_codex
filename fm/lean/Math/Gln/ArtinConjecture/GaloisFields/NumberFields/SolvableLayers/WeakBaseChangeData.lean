import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.SmallerField

set_option autoImplicit false
open NumberField
open ArtinGalois.Data ArtinGalois.BNodes3 ArtinGalois.BNodes10 DworkFamily.St
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.SolvableLayerTower
open ArtinGaloisProofs.DataTransportSubfield

theorem k_le {d1 : I1} (d2 : I2 d1) : d2.k ≤ d2.k' := by
  unfold I2.k'; exact le_sup_left

theorem tower_Q {A B : Fld} (h : A ≤ B) : letI := ArtinGalois.alg h; IsScalarTower ℚ A B := by
  letI := ArtinGalois.alg h
  exact IsScalarTower.of_algebraMap_eq (fun q => Subtype.ext rfl)

theorem gal_top {A B : Fld} (h : A ≤ B) (hB : IsGalois ℚ B) : letI := ArtinGalois.alg h; IsGalois A B := by
  letI := ArtinGalois.alg h
  haveI := tower_Q h
  exact IsGalois.tower_top_of_isGalois ℚ A B

theorem gal_sup (A B : Fld) (hA : IsGalois ℚ A) (hB : IsGalois ℚ B) : IsGalois ℚ ↥(A ⊔ B) := by
  haveI hA' : Normal ℚ A := hA.to_normal
  haveI hB' : Normal ℚ B := hB.to_normal
  have hn : Normal ℚ ↥(A ⊔ B) := @IntermediateField.normal_sup ℚ Qb _ _ _ A B hA' hB'
  have := hn.toIsAlgebraic
  exact isGalois_iff.2 ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, hn⟩

theorem setting (hKF : KFacts) {d1 : I1} (d2 : I2 d1) (L0 K0 : Fld) (hL0 : FinGal L0) (hK : K0 ≤ L0) :
    ArtinGalois.FieldTowers.Setting d2.k d2.k' (L0 ⊔ d2.k') (K0 ⊔ d2.k') := by
  obtain ⟨-, hg, hab⟩ := hKF d1 d2
  have := hL0.1
  have := hL0.2
  have hLk : IsGalois ℚ ↥(L0 ⊔ d2.k') := gal_sup _ _ hL0.2 hg
  refine ⟨k_le d2, le_sup_right, sup_le_sup_right hK _, inferInstance, gal_top _ hg, ?_, gal_top _ hLk,
    gal_top _ hLk⟩
  letI := ArtinGalois.alg (k_le d2)
  haveI := tower_Q (k_le d2)
  intro a b
  exact AlgEquiv.restrictScalars_injective ℚ (hab (a.restrictScalars ℚ) (b.restrictScalars ℚ))



theorem weakBaseChangeData_congr {k M M' : Fld} [NumberField k] [NumberField M] [NumberField M'] (h : M = M')
    (hk : k ≤ M) (hk' : k ≤ M') {S : Finset (RamanujanSelberg.Pl k)} (t : {w : RamanujanSelberg.Pl k // w ∉ S} → Multiset ℂ) :
    ArtinGalois.FieldTowers.WeakBCDat hk t → ArtinGalois.FieldTowers.WeakBCDat hk' t := by
  subst h; exact id

end ArtinGaloisProofs.SolvableLayerTower
