import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.GeometricFrobenius
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)
variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

omit f in
theorem K1_facts {g : 𝔾 B.p} (hg : g ∈ S.K1) : g ∈ S.K ∧ S.rot g = 0 ∧ S.ω g = 1 :=
  ⟨(S.mem_Kω.1 (S.mem_K1.1 hg).1).1, (S.mem_K1.1 hg).2, (S.mem_Kω.1 (S.mem_K1.1 hg).1).2⟩

include f in
theorem affineIndexAction_eq_self_of_mem {g : 𝔾 B.p} (hg : g ∈ S.K1) (j : ZMod B.p) : affineIndexAction A (toAbsoluteGalois B.p g) j = j := by
  obtain ⟨hK, hr, hw⟩ := K1_facts hg
  rw [← act_eq A f hK]
  simp [Setting.act, hr, hw]

include f in
theorem kq_toGQ_eq_conj_of_mem_K1 {g : 𝔾 B.p} (hg : g ∈ S.K1) (j : ZMod B.p) :
    kq A (toAbsoluteGalois B.p g) j = (tj A j)⁻¹ * toAbsoluteGalois B.p g * tj A j := by
  rw [kq, affineIndexAction_eq_self_of_mem A f hg]

theorem axisCharacterUnit_eq_one {y : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) (h1 : A.ψ y = 1) : axisCharacterUnit A k hk hv y hy = 1 :=
  Units.ext (Subtype.ext (by simp [coe_axisCharacterUnit, axisCharacterValue, h1]))

include f in
theorem monomialCocycle_eq_one_of_mem_inertia (hS : SIn) (j : ZMod B.p) {w : Place B.p} (hw : w ∉ pPlaces B.p) {g : 𝔾 B.p} (hgI : g ∈ w.I)
    (hg1 : g ∈ S.K1) : monomialCocycle₂ A k hk hv j g = 1 := by
  have hK := (K1_facts hg1).1
  have hg0 := toGQ_mem_gal_of_mem A f hK
  rw [monomialCocycle_of_mem A k hk hv hg0]
  apply axisCharacterUnit_eq_one
  by_cases hfix : w.IsFixed
  · obtain ⟨v, hch, -, -, hI, -⟩ := hS.Place_IsFixed_exists_qPlace hfix
    have hvI : toAbsoluteGalois B.p g ∈ v.I := hI.mapsTo hgI
    have hvp : v.char ≠ B.p := fun h => hw (by change w.char = Filter.Germ.const B.p; rw [hch, h])
    apply A.unrψ (((tj A j)⁻¹ • v).ideal) ((tj A j)⁻¹ • v).isMaximal
    · rw [QPlace.natCast_mem_iff, QPlace.char_smul]
      intro hd
      exact hvp ((Nat.prime_dvd_prime_iff_eq v.char_prime B.fp.out).1 hd)
    · refine ⟨?_, kq_mem_gal_sup A hg0 j⟩
      rw [kq_toGQ_eq_conj_of_mem_K1 A f hg1]
      show _ ∈ ((tj A j)⁻¹ • v).I
      rw [QPlace.mem_I_smul]
      convert hvI using 1
      group
  · have h1 : toAbsoluteGalois B.p g = 1 := Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hfix hgI
    rw [kq_toGQ_eq_conj_of_mem_K1 A f hg1, h1, mul_one, inv_mul_cancel]
    exact psi_one A

end ArtinGaloisProofs.rk_ax
