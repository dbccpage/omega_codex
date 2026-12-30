import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.EqualPowersMatrix
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius

set_option autoImplicit false

open Polynomial NumberField Filter

noncomputable section
namespace ArtinGaloisProofs.GermFrobeniusPower
open ArtinSoluble

theorem pow_mem_gal {k L : DworkFamily.St.Fld} [FiniteDimensional ℚ L] {P : Ideal AlgebraicIntegers₃} (hP : P.IsMaximal)
    {φ : DworkFamily.St.AbsGaloisRat} (hφ : DworkFamily.St.IsFrob k P φ) {f : ℕ} (hq : DworkFamily.St.qN L P = DworkFamily.St.qN k P ^ f) (hkL : k ≤ L)
    (hunr : ∀ g ∈ DworkFamily.St.Ine P, g ∈ DworkFamily.St.Gal k → g ∈ DworkFamily.St.Gal L) : φ ^ f ∈ DworkFamily.St.Gal L := by
  have : P.IsMaximal := hP
  have : NumberField L := FrobeniusInertiaGalois₂.nf L
  have hg : ∀ a : 𝓞 L, (φ ^ f) • algebraMap (𝓞 L) AlgebraicIntegers₃ a - algebraMap (𝓞 L) AlgebraicIntegers₃ a ∈ P := by
    intro a
    rw [← Ideal.Quotient.eq, FrobeniusInertiaGalois₂.frob_pow hφ f]
    change _ ^ (DworkFamily.St.qN k P ^ f) = _
    rw [← hq]
    have : Finite (𝓞 L ⧸ P.under (𝓞 L)) := Ideal.finiteQuotientOfFreeOfNeBot _ (FrobeniusInertiaGalois₂.under_ne_bot L P)
    letI := Fintype.ofFinite (𝓞 L ⧸ P.under (𝓞 L))
    letI := Ideal.Quotient.field (P.under (𝓞 L))
    let φL : 𝓞 L ⧸ P.under (𝓞 L) →+* AlgebraicIntegers₃ ⧸ P := Ideal.quotientMap P (algebraMap (𝓞 L) AlgebraicIntegers₃) le_rfl
    have e : Ideal.Quotient.mk P (algebraMap (𝓞 L) AlgebraicIntegers₃ a) = φL (Ideal.Quotient.mk _ a) := rfl
    rw [e, ← map_pow, DworkFamily.St.qN, Nat.card_eq_fintype_card, FiniteField.pow_card]
  obtain ⟨h, hL, hi⟩ := FrobeniusInertiaGalois₂.exists_mul_mem_inertia₃ L P (φ ^ f) hg
  have hk : φ ^ f * h ∈ DworkFamily.St.Gal k := mul_mem (pow_mem hφ.1 f) (FrobeniusInertiaGalois₂.Gal_anti hkL hL)
  exact ((DworkFamily.St.Gal L).mul_mem_cancel_right hL).1 (hunr _ hi hk)

theorem isFrob_ofAbsGaloisRat {p : ℕ} [Fact p.Prime] {K : LimitField p} {k : DworkFamily.St.Fld} [NumberField k]
    (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ DworkFamily.St.Gal k) (v : QPlace) {φ : GQ} (hφ : DworkFamily.St.IsFrob k v.ideal φ) :
    (Place.ofQ p v).IsFrob K (ofAbsGaloisRat p φ⁻¹) := by
  have hfs : Z.IsFieldSeq K.toSubgroup fun _ => k.fixingSubgroup :=
    fun s => (hK _).trans (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, FrobeniusInertiaGalois₂.isOpen_Gal k⟩ s)
  obtain ⟨-, hr⟩ := (Z.IsFieldSeq.resDeg hfs (fun _ => v)).exists
  change Z.resDeg k.fixingSubgroup v = (Place.ofQ p v).resDeg K at hr
  obtain ⟨ψ0, hψ0⟩ := v.exists_isFrob
  obtain ⟨hq, -⟩ := Main.LayerFamilies.resDeg_spec (k := k) hψ0
  refine ⟨(hK _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact inv_mem hφ.1), ofAbsGaloisRat p ψ0, Place.isFrobQ_ofSeq fun _ => hψ0, ?_⟩
  rw [← hr, ← map_pow, ← map_inv, ← map_mul]
  refine Z.ofSeq_mem_I (p := p) (v := fun _ => v) (s := fun _ => _) (Filter.Eventually.of_forall fun _ => ?_)
  have a := Main.LayerFamilies.frob_pow (v := v) (g := ψ0⁻¹) hψ0 (Z.resDeg k.fixingSubgroup v)
  have b : ∀ x : AlgebraicIntegers₃, φ • x - x ^ (v.char ^ Z.resDeg k.fixingSubgroup v) ∈ v.ideal := by
    rw [← hq, ← Main.LayerFamilies.qN_eq_absNorm_pl]; exact hφ.2
  simpa [inv_pow] using Main.LayerFamilies.frob_div a b

end ArtinGaloisProofs.GermFrobeniusPower
