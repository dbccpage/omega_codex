import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.InfiniteOrderQuotients
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main

theorem psiO_val {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B) (hv : A.ValIn c)
    {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal (D.kF ⊔ A.M)) : ((A.psiIntegral c g : c.O) : DworkFamily.St.Ql B.p) = (A.ψ g).val 0 0 := by
  unfold ArtinGalois.Fam.F0.psiIntegral
  rw [dif_pos (hv g hg)]

theorem psiO_mul {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B) (hv : A.ValIn c)
    {u v : DworkFamily.St.AbsGaloisRat} (hu : u ∈ DworkFamily.St.Gal (D.kF ⊔ A.M)) (hw : v ∈ DworkFamily.St.Gal (D.kF ⊔ A.M)) :
    A.psiIntegral c (u * v) = A.psiIntegral c u * A.psiIntegral c v := by
  apply Subtype.ext
  rw [Subring.coe_mul, psiO_val A c hv (mul_mem hu hw), psiO_val A c hv hu, psiO_val A c hv hw]
  exact ArtinGaloisProofs.F8E_8a.ps_mul A hu hw

theorem psiO_one {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D) (c : ArtinGalois.Fam.Coef B) (hv : A.ValIn c) :
    A.psiIntegral c 1 = 1 := by
  have h1 := psiO_mul A c hv (one_mem _) (one_mem _)
  rw [mul_one] at h1
  have hne : A.psiIntegral c 1 ≠ 0 := fun h0 => by
    have := psiO_val A c hv (one_mem (DworkFamily.St.Gal (D.kF ⊔ A.M)))
    rw [h0] at this
    exact ArtinGaloisProofs.F8E_8a.ps_ne A 1 (by simpa [ArtinGaloisProofs.F8E_8a.ps] using this.symm)
  exact (mul_right_eq_self₀.1 h1.symm).resolve_right hne

theorem toGQ_mem_gal_kF_sup_M {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {S : ArtinSoluble.R.Setting B.p}
    (hS : G.Fits S) {g : ArtinSoluble.𝔾 B.p} (hg : g ∈ S.kF) (hr : S.rot g = 0) :
    ArtinSoluble.toAbsoluteGalois B.p g ∈ DworkFamily.St.Gal (G.D.kF ⊔ G.A.M) := by
  have hgF : g ∈ S.F := hg.1
  have hgE : g ∈ S.E.E := hg.2
  have h1 := (hS.F g).1 hgF
  have h2 := (hS.E g).1 hgE
  have hc : G.A.cc (ArtinSoluble.toAbsoluteGalois B.p g) = 0 := (hS.rot g hgF) ▸ hr
  have h3 := (G.A.hM _).2 ⟨h1, hc⟩
  show ArtinSoluble.toAbsoluteGalois B.p g ∈ (G.D.kF ⊔ G.A.M).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  refine ⟨?_, h3⟩
  show ArtinSoluble.toAbsoluteGalois B.p g ∈ (B.E ⊔ G.D.F).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]
  exact ⟨h2, h1⟩

set_option maxHeartbeats 800000 in
theorem psiEx : PsiEx := by
  intro B Δ c G _ S hS
  classical
  have hv : G.A.ValIn c := G.seed.2.2.1
  have hkF : ∀ g, g ∈ S.kF → g ∈ S.F := fun g hg => hg.1
  have hHeightMulLe : ∀ g h, (g ∈ S.kF ∧ S.rot g = 0) → (h ∈ S.kF ∧ S.rot h = 0) → (g * h ∈ S.kF ∧ S.rot (g * h) = 0) :=
    fun g h hg hh => ⟨mul_mem hg.1 hh.1, by rw [S.rot_mul g (hkF g hg.1) h (hkF h hh.1), hg.2, hh.2]; ring⟩
  let χ : ArtinSoluble.𝔾 B.p → c.Oˣ := fun g => if h : g ∈ S.kF ∧ S.rot g = 0 then
    ⟨G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g), G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g)⁻¹,
      by rw [← psiO_mul G.A c hv (toGQ_mem_gal_kF_sup_M hS h.1 h.2) (inv_mem (toGQ_mem_gal_kF_sup_M hS h.1 h.2)), mul_inv_cancel,
        psiO_one G.A c hv],
      by rw [← psiO_mul G.A c hv (inv_mem (toGQ_mem_gal_kF_sup_M hS h.1 h.2)) (toGQ_mem_gal_kF_sup_M hS h.1 h.2), inv_mul_cancel,
        psiO_one G.A c hv]⟩ else 1
  have hχ : ∀ g, (h : g ∈ S.kF ∧ S.rot g = 0) → (χ g : c.O) = G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g) := fun g h => by
    simp only [χ, dif_pos h]
  have hχmul : ∀ g h, (g ∈ S.kF ∧ S.rot g = 0) → (h ∈ S.kF ∧ S.rot h = 0) → χ (g * h) = χ g * χ h :=
    fun g h hg hh => Units.ext (by
      rw [Units.val_mul, hχ _ (hHeightMulLe g h hg hh), hχ _ hg, hχ _ hh, map_mul]
      exact psiO_mul G.A c hv (toGQ_mem_gal_kF_sup_M hS hg.1 hg.2) (toGQ_mem_gal_kF_sup_M hS hh.1 hh.2))
  let u : ZMod B.p → ArtinSoluble.𝔾 B.p := fun j => if j = 0 then 1 else Classical.choose (S.rot_surj j)
  have hu : ∀ j, u j ∈ S.kF ∧ S.act (u j) 0 = j := fun j => by
    by_cases hj : j = 0
    · simp only [u, hj]
      exact ⟨one_mem _, S.act_one 0⟩
    · simp only [u, if_neg hj]
      obtain ⟨hg, hr⟩ := Classical.choose_spec (S.rot_surj j)
      exact ⟨S.K_le_kF (S.Kω_le_K hg), by simp [ArtinSoluble.R.Setting.act, hr]⟩
  have hu0 : u 0 = 1 := if_pos rfl
  have key : ∀ k, S.act (u k)⁻¹ k = 0 := fun k => by
    have := S.act_mul (hkF _ (inv_mem (hu k).1)) (hkF _ (hu k).1) 0
    rw [inv_mul_cancel, S.act_one, (hu k).2] at this
    exact this.symm
  have hstab : ∀ g j, g ∈ S.kF → ((u (S.act g j))⁻¹ * g * u j ∈ S.kF ∧ S.rot ((u (S.act g j))⁻¹ * g * u j) = 0) :=
    fun g j hg => by
    have hk := hu (S.act g j)
    have hj := hu j
    have hx : (u (S.act g j))⁻¹ * g * u j ∈ S.kF := mul_mem (mul_mem (inv_mem hk.1) hg) hj.1
    refine ⟨hx, ?_⟩
    have e1 : S.act ((u (S.act g j))⁻¹ * g * u j) 0 = 0 := by
      rw [S.act_mul (hkF _ (mul_mem (inv_mem hk.1) hg)) (hkF _ hj.1), hj.2,
        S.act_mul (hkF _ (inv_mem hk.1)) (hkF _ hg)]
      exact key _
    simpa [ArtinSoluble.R.Setting.act] using e1
  refine ⟨fun j g => if g ∈ S.kF then χ ((u (S.act g j))⁻¹ * g * u j) else 1, ?_, ?_⟩
  · intro j g hg h hh
    simp only [if_pos (mul_mem hg hh), if_pos hg, if_pos hh]
    rw [← hχmul _ _ (hstab g (S.act h j) hg) (hstab h j hh), S.act_mul (hkF g hg) (hkF h hh)]
    congr 1
    group
  · intro g hg hr
    have h0 : S.act g 0 = 0 := by simp [ArtinSoluble.R.Setting.act, hr]
    simp only [if_pos hg, h0, hu0, inv_one, one_mul, mul_one]
    exact hχ g ⟨hg, hr⟩

end ArtinGaloisProofs.DeformationModelRings
