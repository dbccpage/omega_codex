import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.TwistReadingStatements
import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.MovingPrimes
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.ClassGroupAndUnits
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter
open scoped Classical Pointwise NumberField
noncomputable section

namespace ArtinGaloisProofs.TotalRamificationTransport
open ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Gal Ine Fld)
open ArtinGalois.Fam (Base Datum F0 Lies)

section gen
variable {p : ℕ} [Fact p.Prime]

theorem totRam_smul {F : LimitField p} {f : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc F f) {h : 𝔾 p} (hh : h ∈ F) {w : Place p}
    (hw : C.TotRam w) : C.TotRam (h • w) := by
  intro a
  obtain ⟨g, hg, e⟩ := hw a
  refine ⟨(⟨h, hh⟩ : F.toSubgroup) * g * (⟨h, hh⟩ : F.toSubgroup)⁻¹, ?_, ?_⟩
  · rw [Place.mem_I_smul]
    simpa [mul_assoc] using hg
  · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, e]

theorem totRam_inertia (S : Setting p) {n : ℕ} (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc S.F (p ^ n)) {w : Place p} (hw : C.TotRam w)
    (a : Multiplicative (ZMod (p ^ n))) :
    ∃ x : S.GK, (x : 𝔾 p) ∈ w.I ∧ C.π ⟨x, S.K_le_F x.2⟩ = a := by
  let H : Subgroup S.F.toSubgroup := S.K.toSubgroup.subgroupOf S.F.toSubgroup
  haveI : H.Normal := ⟨fun x hx g => S.conj_mem_K g.2 hx⟩
  have hc : Nat.Coprime H.index (p ^ n) :=
    (((Fact.out : p.Prime).coprime_iff_not_dvd.2 S.not_dvd_relIndex).symm).pow_right n
  let u := ZMod.unitOfCoprime H.index hc
  obtain ⟨g, hg, e⟩ := hw (.ofAdd (((u⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * a.toAdd))
  have hK : ((g ^ H.index : S.F.toSubgroup) : 𝔾 p) ∈ S.K := H.pow_index_mem g
  refine ⟨⟨_, hK⟩, ?_, ?_⟩
  · show ((g ^ H.index : S.F.toSubgroup) : 𝔾 p) ∈ w.I
    rw [SubmonoidClass.coe_pow]
    exact pow_mem hg _
  · show C.π (g ^ H.index) = a
    rw [map_pow, e, ← ofAdd_nsmul, nsmul_eq_mul]
    change Multiplicative.ofAdd (((u : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * _) = a
    rw [← mul_assoc, Units.mul_inv, one_mul, ofAdd_toAdd]

theorem toGQ_mem_I_of_mem_I {v : QPlace} {x : 𝔾 p} (hx : x ∈ (Place.ofQ p v).I) : toAbsoluteGalois p x ∈ v.I := by
  rw [Place.ofQ, Place.I_ofSeq] at hx
  refine closure_minimal ?_ (v.isClosed_I.preimage (toAbsoluteGalois p).continuous) hx
  rintro _ ⟨s, hs, rfl⟩
  show toAbsoluteGalois p (ofSeq p s) ∈ v.I
  rw [toAbsGaloisRat_ofSeq]
  exact v.isClosed_I.mem_of_tendsto (tendsto_ultralimit s) hs

theorem under_smul {k : Fld} {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ Gal k) (P : Ideal DworkFamily.St.Zb) :
    (g • P).under (𝓞 k) = P.under (𝓞 k) := by
  ext x
  simp only [Ideal.under_def, Ideal.mem_comap]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (algebraMap (𝓞 k) DworkFamily.St.Zb x) = algebraMap (𝓞 k) DworkFamily.St.Zb x :=
    Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff k _).1 ((Gal k).inv_mem hg) _ (x : k).2)
  rw [this]

end gen

variable {B : Base} {Δ : FamilySystemData B}

section red
variable {D : Datum B} {A : F0 D} {S : Setting B.p} {n : ℕ} (f : Fits Δ A S) (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc S.F (B.p ^ n))

def red : Gal D.K →* Multiplicative (ZMod (B.p ^ n)) :=
  (C.π.comp (Subgroup.inclusion S.K_le_F)).comp
    (((ofAbsGaloisRat B.p).comp (Gal D.K).subtype).codRestrict S.K.toSubgroup
      fun g => (f.K _).2 (by rw [MonoidHom.comp_apply, toAbsGaloisRat_ofAbsGaloisRat]; exact g.2))

theorem red_toGQ_eq_pi (x : S.GK) (hx : toAbsoluteGalois B.p x ∈ Gal D.K) :
    red f C ⟨toAbsoluteGalois B.p x, hx⟩ = C.π ⟨x, S.K_le_F x.2⟩ := by
  have hy : ofAbsGaloisRat B.p (toAbsoluteGalois B.p x) ∈ S.K := (f.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hx)
  show C.π ⟨ofAbsGaloisRat B.p (toAbsoluteGalois B.p x), S.K_le_F hy⟩ = _
  have h1 := C.fixed
    (⟨ofAbsGaloisRat B.p (toAbsoluteGalois B.p x), S.K_le_F hy⟩ * (⟨(x : 𝔾 B.p), S.K_le_F x.2⟩ : S.F.toSubgroup)⁻¹)
    (by
      show toAbsoluteGalois B.p (ofAbsGaloisRat B.p (toAbsoluteGalois B.p x) * (x : 𝔾 B.p)⁻¹) = 1
      rw [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, mul_inv_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

theorem red_eq_one {D' : Datum B} {A' : F0 D'} {S' : Setting B.p} (f' : Fits Δ A' S') (hC : C.Cuts S'.F)
    (hK : D'.K = D.K ⊔ D'.F) (g : Gal D.K) : red f C g = 1 ↔ g.1 ∈ Gal D'.K := by
  have h1 : g.1 ∈ Gal D'.K ↔ g.1 ∈ Gal D'.F := by
    rw [hK, Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
    exact and_iff_right g.2
  rw [h1]
  refine (hC.2 _).symm.trans ?_
  show ofAbsGaloisRat B.p g.1 ∈ S'.F ↔ _
  rw [f'.F, toAbsGaloisRat_ofAbsGaloisRat]

theorem red_surj (τ : S.GK) (hτ : C.π ⟨τ, S.K_le_F τ.2⟩ = .ofAdd 1) : Function.Surjective (red f C) := by
  haveI : NeZero (B.p ^ n) := ⟨pow_ne_zero n (Fact.out : B.p.Prime).ne_zero⟩
  intro a
  refine ⟨⟨toAbsoluteGalois B.p τ, (f.K _).1 τ.2⟩ ^ a.toAdd.val, ?_⟩
  rw [map_pow, red_toGQ_eq_pi f C τ, hτ, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]

end red

section chars
variable {N : ℕ} [NeZero N] {R : Type} [CommRing R] (ι : R →+* ℂ)

def toC (η : Multiplicative (ZMod N) →* Rˣ) : Multiplicative (ZMod N) →* ℂˣ := (Units.map ι.toMonoidHom).comp η

theorem hom_ext {M : Type} [Monoid M] {a b : Multiplicative (ZMod N) →* M}
    (h : a (.ofAdd 1) = b (.ofAdd 1)) : a = b :=
  MonoidHom.ext fun x => by
    have e : x = Multiplicative.ofAdd (1 : ZMod N) ^ x.toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [e, map_pow, map_pow, h]

theorem toC_bijective (hι : Function.Injective ι) (hN : Nat.card (Multiplicative (ZMod N) →* Rˣ) = N) :
    Function.Bijective (toC ι (N := N)) := by
  have hi : Function.Injective (toC ι (N := N)) := fun a b h =>
    MonoidHom.ext fun x => Units.map_injective hι (DFunLike.congr_fun h x)
  let r : (Multiplicative (ZMod N) →* ℂˣ) → rootsOfUnity N ℂ := fun χ => ⟨χ (.ofAdd 1), by
    rw [mem_rootsOfUnity, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]⟩
  have hr : Function.Injective r := fun a b h => hom_ext (congrArg Subtype.val h)
  haveI : Finite (Multiplicative (ZMod N) →* ℂˣ) := Finite.of_injective r hr
  refine hi.bijective_of_nat_card_le ?_
  rw [hN]
  refine (Nat.card_le_card_of_injective r hr).trans_eq ?_
  rw [Complex.card_rootsOfUnity]

end chars

end ArtinGaloisProofs.TotalRamificationTransport
