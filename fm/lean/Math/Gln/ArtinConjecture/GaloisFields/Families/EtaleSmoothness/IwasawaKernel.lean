import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.CoordinateProjection
set_option autoImplicit false
open IsLocalRing ArtinSoluble
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.ReciprocityTheoremAssembly

section maps
variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {A : ArtinGalois.Fam.F0 D} {m : ℕ} (b : Bas D m) (Jd : Set (Fin m))
  (j : ArtinGalois.Fam.WeightGroup D →* A.Wax) (hj : Continuous j)

def firstFactorAxisHom : ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D →ₜ* A.Wax := ⟨j.comp (MonoidHom.fst _ _), hj.comp continuous_fst⟩

def complementCoordinateSection : Multiplicative ({i // i ∉ Jd} → ℤ_[B.p]) →ₜ* ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D :=
  (b.b : PadicIntPower B.p m →ₜ* _).comp (extHom Jd)

def complementCoordinateProjection : ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D →ₜ* Multiplicative ({i // i ∉ Jd} → ℤ_[B.p]) :=
  (qHom Jd).comp (b.b.symm : _ →ₜ* PadicIntPower B.p m)

variable {b Jd}
variable (hJd : ∀ y : PadicIntPower B.p m, (b.b y).1 = 1 ↔ ∀ i ∉ Jd, Multiplicative.toAdd y i = 0)
include hJd

theorem fst_ext (y : PadicIntPower B.p m) : (b.b (extHom Jd (qHom Jd y))).1 = (b.b y).1 := by
  have h0 : (b.b (y * (extHom Jd (qHom Jd y))⁻¹)).1 = 1 := (hJd _).2 fun i hi => by
    rw [toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, toAdd_extHom Jd _ i hi]
    exact add_neg_cancel _
  have := congrArg Prod.fst (map_mul b.b (y * (extHom Jd (qHom Jd y))⁻¹) (extHom Jd (qHom Jd y)))
  rw [inv_mul_cancel_right, Prod.fst_mul, h0, one_mul] at this
  exact this.symm

theorem firstFactorAxisHom_eq_comp_section_comp_projection : firstFactorAxisHom j hj = ((firstFactorAxisHom j hj).comp (complementCoordinateSection b Jd)).comp (complementCoordinateProjection b Jd) := by
  refine DFunLike.ext _ _ fun g => ?_
  show j g.1 = j (b.b (extHom Jd (qHom Jd (b.b.symm g)))).1
  rw [fst_ext hJd, ContinuousMulEquiv.apply_symm_apply]

theorem firstFactorAxisHom_comp_section_projection : (firstFactorAxisHom j hj).comp ((complementCoordinateSection b Jd).comp (complementCoordinateProjection b Jd)) = firstFactorAxisHom j hj := by
  refine DFunLike.ext _ _ fun g => ?_
  show j (b.b (extHom Jd (qHom Jd (b.b.symm g)))).1 = j g.1
  rw [fst_ext hJd, ContinuousMulEquiv.apply_symm_apply]

theorem firstFactorAxisHom_comp_section_injective (hinj : Function.Injective j) : Function.Injective ((firstFactorAxisHom j hj).comp (complementCoordinateSection b Jd)) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  have h1 : (b.b (extHom Jd z)).1 = 1 := hinj (hz.trans (map_one j).symm)
  apply Multiplicative.toAdd.injective
  funext i
  have := ((hJd _).1 h1) i.1 i.2
  rw [toAdd_extHom Jd z i.1 i.2] at this
  exact this

omit hJd in
set_option maxHeartbeats 800000 in
open Classical in
theorem r_basis (i : Fin m) : ((complementCoordinateSection b Jd).comp (complementCoordinateProjection b Jd)) (b.b (Multiplicative.ofAdd (Pi.single i 1))) =
    if i ∈ Jd then 1 else b.b (Multiplicative.ofAdd (Pi.single i 1)) := by
  show b.b (extHom Jd (qHom Jd (b.b.symm (b.b _)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply, extHom_qHom_basis]
  split_ifs <;> simp

omit hJd in
set_option maxHeartbeats 800000 in
theorem coords_r (Fr : Type) [CommRing Fr] [PComplete B.p Fr] (y : Iwasawa Fr (ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D)) :
    Iwasawa.coords Fr b.b.symm (Iwasawa.push Fr ((complementCoordinateSection b Jd).comp (complementCoordinateProjection b Jd)) y) =
      substZeroVariables Jd (Iwasawa.coords Fr b.b.symm y) := by
  classical
  have hb : ∀ i, Iwasawa.coords Fr b.b.symm (Iwasawa.of Fr (b.b (Multiplicative.ofAdd (Pi.single i 1)))) =
      1 + MvPowerSeries.X i := fun i => by simpa using Iwasawa.coords_of_basis (A := Fr) b.b.symm i
  have hval : ∀ i, Iwasawa.coords Fr b.b.symm (Iwasawa.push Fr ((complementCoordinateSection b Jd).comp (complementCoordinateProjection b Jd))
      (Iwasawa.of Fr (b.b (Multiplicative.ofAdd (Pi.single i 1))))) =
      if i ∈ Jd then 1 else 1 + MvPowerSeries.X i := by
    intro i
    rw [Iwasawa.push_of, r_basis]
    split_ifs
    · rw [map_one, map_one]
    · exact hb i
  have hext : (Iwasawa.coords Fr b.b.symm).toAlgHom.toRingHom.comp
      (Iwasawa.push Fr ((complementCoordinateSection b Jd).comp (complementCoordinateProjection b Jd))).toRingHom =
      (substZeroVariables Jd).comp (Iwasawa.coords Fr b.b.symm).toAlgHom.toRingHom := by
    refine Iwasawa.ringHom_ext_basis b.b.symm
      ((⊥ : Ideal Fr).comap (MvPowerSeries.constantCoeff (σ := Fin m))) (fun i => ?_) (fun a => ?_)
      (fun i => ?_)
    · simp only [ContinuousMulEquiv.symm_symm]
      erw [hval i]
      split_ifs
      · rw [sub_self]; exact Submodule.zero_mem _
      · rw [add_sub_cancel_left, Ideal.mem_comap, MvPowerSeries.constantCoeff_X]; exact Submodule.zero_mem _
    · simp only [RingHom.comp_apply]
      erw [AlgHom.commutes, AlgEquiv.commutes]
      exact (substZeroVariables_C Jd a).symm
    · simp only [ContinuousMulEquiv.symm_symm, RingHom.comp_apply]
      erw [hval i, hb i]
      rw [map_add, map_one]
      split_ifs with h
      · rw [substZeroVariables_X_of_mem Jd h, add_zero]
      · rw [substZeroVariables_X_of_notMem Jd h]
  exact DFunLike.congr_fun hext y

theorem step (hinj : Function.Injective j) (Fr : Type) [CommRing Fr] [PComplete B.p Fr]
    (y : Iwasawa Fr (ArtinGalois.Fam.WeightGroup D × ArtinGalois.Fam.Dg D)) :
    Iwasawa.push Fr (firstFactorAxisHom j hj) y = 0 ↔ substZeroVariables Jd (Iwasawa.coords Fr b.b.symm y) = 0 := by
  rw [← coords_r, map_eq_zero_iff _ (Iwasawa.coords Fr b.b.symm).injective]
  constructor
  · intro h0
    rw [firstFactorAxisHom_eq_comp_section_comp_projection j hj hJd, ← Iwasawa.push_push] at h0
    have h1 := (Iwasawa.push_injective (A := Fr) (firstFactorAxisHom_comp_section_injective j hj hJd hinj)) (h0.trans (map_zero _).symm)
    rw [← Iwasawa.push_push, h1, map_zero]
  · intro h0
    rw [← firstFactorAxisHom_comp_section_projection j hj hJd, ← Iwasawa.push_push, h0, map_zero]

end maps
end ArtinGaloisProofs.rk_l2
