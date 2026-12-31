import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.InducedCharpoly
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_ax
open ArtinGalois.Fam (Base Datum Coef F0)
open DworkFamily.St (AbsGaloisRat Gal)
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly

variable {B : Base} {D : Datum B} (A : F0 D) {Δ : ArtinGalois.ReciprocityTheoremAssembly.FamilySystemData B} {S : Setting B.p} (f : ArtinGalois.ReciprocityTheoremAssembly.Fits Δ A S)
variable {c : Coef B} (k : PadicCoefficientRing₂ B.p) (hk : k.O = ArtinGalois.Fam.Oof B c.Ep) (hv : A.ValIn c)

theorem axisCharacterValue_conj {t y : AbsGaloisRat} (ht : t ∈ Gal (D.kF ⊔ A.M)) (hy : y ∈ Gal (D.kF ⊔ A.M)) :
    axisCharacterValue A (t⁻¹ * y * t) = axisCharacterValue A y := by
  rw [axisCharacterValue_mul A (mul_mem (inv_mem ht) hy) ht, axisCharacterValue_mul A (inv_mem ht) hy]
  have h1 : axisCharacterValue A t⁻¹ * axisCharacterValue A t = 1 := by rw [← axisCharacterValue_mul A (inv_mem ht) ht, inv_mul_cancel, axisCharacterValue_one]
  linear_combination axisCharacterValue A y * h1

include f in
theorem coe_monomialCocycle_zero {g : 𝔾 B.p} (hg : g ∈ S.K) (h0 : S.rot g = 0) :
    ((monomialCocycle₂ A k hk hv 0 g : k.O) : DworkFamily.St.Ql B.p) = (A.psiIntegral c (toAbsoluteGalois B.p g) : DworkFamily.St.Ql B.p) := by
  have hg0 := toGQ_mem_gal_of_mem A f hg
  have hc : A.cc (toAbsoluteGalois B.p g) = 0 := by rw [← f.rot g (S.K_le_F hg)]; exact h0
  have hgH : toAbsoluteGalois B.p g ∈ Gal (D.kF ⊔ A.M) := (mem_gal_kF_sup_iff_cocycle_eq_zero A hg0).2 hc
  have htH : tj A 0 ∈ Gal (D.kF ⊔ A.M) := (mem_gal_kF_sup_iff_cocycle_eq_zero A (cosetRepresentative_mem_gal A 0)).2 (cocycle_cosetRepresentative A 0)
  rw [monomialCocycle_of_mem A k hk hv hg0, coe_axisCharacterUnit, F0.psiIntegral, dif_pos (hv _ hgH)]
  have : affineIndexAction A (toAbsoluteGalois B.p g) 0 = 0 := by simp [affineIndexAction, hc]
  rw [kq, this]
  exact axisCharacterValue_conj A htH hgH

include hk in
theorem nonunit_of_norm {x : k.O} (hx : ‖(x : DworkFamily.St.Ql B.p)‖ < 1) : x ∈ nonunits k.O := by
  intro ⟨u, hu⟩
  have h1 : ‖((u⁻¹ : k.Oˣ) : k.O).1‖ ≤ 1 := by
    have hm : ((u⁻¹ : k.Oˣ) : k.O).1 ∈ ArtinGalois.Fam.Oof B c.Ep := by rw [← hk]; exact ((u⁻¹ : k.Oˣ) : k.O).2
    exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.mp hm.2
  have h2 : (x : DworkFamily.St.Ql B.p) * ((u⁻¹ : k.Oˣ) : k.O).1 = 1 := by
    have := congrArg Subtype.val (Units.mul_inv u)
    rw [← hu]
    rw [Subring.coe_mul] at this
    exact this
  have h3 := congrArg norm h2
  rw [norm_mul, norm_one] at h3
  have : ‖(x : DworkFamily.St.Ql B.p)‖ * ‖((u⁻¹ : k.Oˣ) : k.O).1‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h1) hx
  linarith

include f in
theorem monomialCocycle_sub_one_mem_nonunits (j : ZMod B.p) {g : 𝔾 B.p} (hg : g ∈ S.K) : (monomialCocycle₂ A k hk hv j g : k.O) - 1 ∈ nonunits k.O := by
  apply nonunit_of_norm k hk
  have hg0 := toGQ_mem_gal_of_mem A f hg
  rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, monomialCocycle_of_mem A k hk hv hg0, coe_axisCharacterUnit]
  exact A.prop _ (kq_mem_gal_sup A hg0 j)

end ArtinGaloisProofs.rk_ax
