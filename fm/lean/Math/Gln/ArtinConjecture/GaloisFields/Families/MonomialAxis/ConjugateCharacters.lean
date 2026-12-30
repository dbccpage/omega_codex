import Gln.ArtinConjecture.GaloisFields.Families.MonomialAxis.Unramified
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
theorem act_K1 {g : 𝔾 B.p} (hg : g ∈ S.K1) (b : ZMod B.p) : S.act g b = b := by
  obtain ⟨-, hr, hw⟩ := K1_facts hg
  simp [Setting.act, hr, hw]

include f in
theorem xi_K1 {g : 𝔾 B.p} (hg : g ∈ S.K1) (b : ZMod B.p) (i : Fin S.d) :
    (S.ξ b g).toAdd i = A.xj (sig A b) (toAbsoluteGalois B.p g) (Fin.cast f.d i) := by
  have hK := (K1_facts hg).1
  have e := xi_decomp A f hK b
  have e2 : S.ξ b g = S.ξ 0 ((hL A (S.act g b))⁻¹ * g * hL A b) := by
    rw [e]; simp only [act_K1 hg b]; exact mul_inv_cancel_comm _ _
  rw [e2, f.ξ _ (liftedRepresentative_inv_mul_mul_mem A f hK b) (rot_liftedRepresentative_inv_mul_mul A f hK b), toGQ_hL_inv_mul_mul_hL A f hK b, kq_toGQ_eq_conj_of_mem_K1 A f hg]
  rfl

include f in
theorem coe_monomialCocycle_eq_axisCharacterValue_conj {g : 𝔾 B.p} (hg : g ∈ S.K1) (b : ZMod B.p) :
    ((monomialCocycle₂ A k hk hv b g : k.O) : DworkFamily.St.Ql B.p) = axisCharacterValue A ((A.t (sig A b))⁻¹ * toAbsoluteGalois B.p g * A.t (sig A b)) := by
  rw [monomialCocycle_of_mem A k hk hv (toGQ_mem_gal_of_mem A f (K1_facts hg).1), coe_axisCharacterUnit, kq_toGQ_eq_conj_of_mem_K1 A f hg]
  rfl

include f in
theorem mem_K1_iff_toGQ_mem_gal (g : 𝔾 B.p) : g ∈ S.K1 ↔ toAbsoluteGalois B.p g ∈ Gal A.TildeCompositumField := by
  rw [F0.TildeCompositumField, show Gal (D.K ⊔ A.Mt) = Gal D.K ⊓ Gal A.Mt from IntermediateField.fixingSubgroup_sup,
    Subgroup.mem_inf, A.hMt, S.mem_K1, S.mem_Kω]
  constructor
  · rintro ⟨⟨hK, hw⟩, hr⟩
    have hK0 := toGQ_mem_gal_of_mem A f hK
    refine ⟨hK0, gal_K_le_gal_F₃ hK0, ?_, ?_⟩
    · rw [← f.rot g (S.K_le_F hK)]; exact hr
    · rw [← f.ω g, hw]; rfl
  · rintro ⟨hK0, -, hc, hw⟩
    have hK : g ∈ S.K := (f.K g).2 hK0
    refine ⟨⟨hK, ?_⟩, ?_⟩
    · have : ((S.ω g : ℤˣ) : ℤ) = 1 := by rw [f.ω g, hw]
      exact Units.val_eq_one.1 this
    · rw [f.rot g (S.K_le_F hK)]; exact hc

theorem finiteDimensional_Kt₂ : FiniteDimensional ℚ A.TildeCompositumField := by
  haveI := A.finiteDimensional_Mt
  haveI : FiniteDimensional ℚ D.K := inferInstance
  exact IntermediateField.finiteDimensional_sup _ _

theorem a_inv {y : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) : A.a y⁻¹ = - A.a y := by
  have h := A.isW.hom y hy y⁻¹ (inv_mem hy)
  have h1 := A.isW.hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have h0 : A.a 1 = 0 := by simpa using h1
  rw [mul_inv_cancel, h0] at h
  linear_combination -h

theorem psi_inv {y : AbsGaloisRat} (hy : y ∈ Gal (D.kF ⊔ A.M)) : A.ψ y⁻¹ = (A.ψ y)⁻¹ := by
  have := psi_mul A hy (inv_mem hy)
  rw [mul_inv_cancel, psi_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

end ArtinGaloisProofs.rk_ax
