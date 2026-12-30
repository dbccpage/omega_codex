import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.ArtinDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

section loc
variable {F : Fld} [NumberField F]

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_over (v : RamanujanSelberg.Pl F) : ∃ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i := by
  letI : Algebra F (lf v).Kb := ((algebraMap (lf v).K (lf v).Kb).comp (algebraMap F (lf v).K)).toAlgebra
  let i0 : Qb →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  exact ⟨i0.toRingHom, fun a => i0.commutes a⟩

theorem exists_img (v : RamanujanSelberg.Pl F) (i : Qb →+* (lf v).Kb) (w : (lf v).W) : ∃ g : AbsGaloisRat, RegularReciprocity.St.IsWeilGroupImage i w g :=
  exists_lift i ((w.1.1 : (lf v).Kb ≃ₐ[(lf v).K] (lf v).Kb).toRingEquiv.toRingHom.comp i)

theorem img_unique {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {w : (lf v).W} {g g' : AbsGaloisRat}
    (h : RegularReciprocity.St.IsWeilGroupImage i w g) (h' : RegularReciprocity.St.IsWeilGroupImage i w g') : g = g' :=
  AlgEquiv.ext fun x => i.injective (by rw [h x, h' x])

theorem img_mul {v : RamanujanSelberg.Pl F} {i : Qb →+* (lf v).Kb} {w w' : (lf v).W} {g g' : AbsGaloisRat}
    (h : RegularReciprocity.St.IsWeilGroupImage i w g) (h' : RegularReciprocity.St.IsWeilGroupImage i w' g') : RegularReciprocity.St.IsWeilGroupImage i (w * w') (g * g') := by
  intro x
  rw [AlgEquiv.mul_apply, h, h']
  rfl

theorem img_one {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) : RegularReciprocity.St.IsWeilGroupImage i (1 : (lf v).W) 1 := fun _ => rfl

def gw {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (w : (lf v).W) : AbsGaloisRat := (exists_img v i w).choose

theorem img_gw {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (w : (lf v).W) : RegularReciprocity.St.IsWeilGroupImage i w (gw i w) :=
  (exists_img v i w).choose_spec

theorem over_conj {v : RamanujanSelberg.Pl F} {i i' : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) (hi' : RegularReciprocity.St.Over v i') :
    ∃ τ ∈ Gal F, ∀ x, i (τ x) = i' x := by
  obtain ⟨τ, hτ⟩ := exists_lift i i'
  refine ⟨τ, (mem_gal τ).2 fun a => i.injective ?_, hτ⟩
  rw [hτ, hi, hi']

theorem tr_conj_rho {d : ℕ} {σ : AbsGaloisRat → GL (Fin d) ℂ} (hσ : ArtinGalois.Aut.ArtinRep F σ) {τ g : AbsGaloisRat} (hτ : τ ∈ Gal F)
    (hg : g ∈ Gal F) : (σ (τ * g * τ⁻¹)).val.trace = (σ g).val.trace := by
  have h1 := hσ.1 _ (mul_mem hτ hg) _ (inv_mem hτ)
  have h2 := hσ.1 _ hτ _ hg
  have h4 : (σ τ⁻¹).val * (σ τ).val = 1 := by
    rw [← Units.val_mul, ← hσ.1 _ (inv_mem hτ) _ hτ, inv_mul_cancel, rho_one hσ, Units.val_one]
  rw [h1, h2, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, h4, one_mul]

theorem inv_top {x : LocalCorrespondence.LF} {m : ℕ} (V : WD x m) : V.inv = ⊤ ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1 := by
  unfold LocalCorrespondence.WD.inv
  rw [eq_top_iff]
  simp only [le_iInf_iff, top_le_iff, LinearMap.ker_eq_top]
  constructor
  · intro h w hw
    have := h w hw
    refine sub_eq_zero.1 (Matrix.ext_iff_mulVec.2 fun y => ?_)
    have h2 := LinearMap.congr_fun this y
    simp only [LinearMap.zero_apply, Matrix.mulVecLin_apply] at h2
    rw [h2, Matrix.zero_mulVec]
  · intro h w hw
    rw [h w hw, sub_self]
    ext y
    simp

variable {d : ℕ}

def mkρ {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) (σ : AbsGaloisRat → GL (Fin d) ℂ)
    (hσ : ArtinGalois.Aut.ArtinRep F σ) : (lf v).W →* LocalCorrespondence.Mat d where
  toFun w := (σ (gw i w)).val
  map_one' := by rw [img_unique (img_gw i 1) (img_one i), rho_one hσ, Units.val_one]
  map_mul' w w' := by
    rw [img_unique (img_gw i (w * w')) (img_mul (img_gw i w) (img_gw i w')),
      hσ.1 _ (img_gal hi (img_gw i w)) _ (img_gal hi (img_gw i w')), Units.val_mul]

def weilDeligneOfGaloisRep {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) (σ : AbsGaloisRat → GL (Fin d) ℂ)
    (hσ : ArtinGalois.Aut.ArtinRep F σ) (hsm : IsOpen {w : (lf v).W | mkρ i hi σ hσ w = 1}) : WD (lf v) d where
  ρ := mkρ i hi σ hσ
  N := 0
  smooth := hsm
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    obtain ⟨m, hm, h⟩ := finOrd hσ (img_gal hi (img_gw i w))
    exact isSemisimple_of_pow_eq_one _ m hm h

variable {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem ker_sub (hρ : ArtinGalois.Aut.ArtinRep F ρ) (A : ArtinGalois.Par.Fam F) (hA : ArtinGalois.Par.OfArtin F ρ A)
    (σ : AbsGaloisRat → GL (Fin d) ℂ) (hσ : ArtinGalois.Aut.ArtinRep F σ) (hfac : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → σ g = σ h)
    {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) {w : (lf v).W} (hw : (A.fin v).ρ w = 1) :
    mkρ i hi σ hσ w = 1 := by
  have hg := img_gw i w
  have hgF := img_gal hi hg
  have ht := (hA.2.1 v i hi).2 w _ hg
  have e1 : (A.fin v).tr w = (n : ℂ) := by
    show ((A.fin v).ρ w).trace = _
    rw [hw, Matrix.trace_one, Fintype.card_fin, hA.1]
  rw [e1] at ht
  obtain ⟨m, hm, hpow⟩ := finOrd hρ hgF
  have h1 : (ρ (gw i w)).val = 1 := fin_one _ m hm hpow ht.symm
  have h2 : ρ (gw i w) = ρ 1 := by rw [rho_one hρ]; exact Units.ext h1
  show (σ (gw i w)).val = 1
  rw [hfac _ hgF 1 (one_mem _) h2, rho_one hσ, Units.val_one]

theorem mk_smooth (hρ : ArtinGalois.Aut.ArtinRep F ρ) (A : ArtinGalois.Par.Fam F) (hA : ArtinGalois.Par.OfArtin F ρ A)
    (σ : AbsGaloisRat → GL (Fin d) ℂ) (hσ : ArtinGalois.Aut.ArtinRep F σ) (hfac : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → σ g = σ h)
    {v : RamanujanSelberg.Pl F} (i : Qb →+* (lf v).Kb) (hi : RegularReciprocity.St.Over v i) :
    IsOpen {w : (lf v).W | mkρ i hi σ hσ w = 1} := by
  let S : Subgroup (lf v).W :=
    { carrier := {w | mkρ i hi σ hσ w = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb, mul_one]
      one_mem' := map_one _
      inv_mem' := fun {w} hw => by
        simp only [Set.mem_ofPred_eq] at hw ⊢
        have := map_mul (mkρ i hi σ hσ) w⁻¹ w
        rw [inv_mul_cancel, map_one, hw, mul_one] at this
        exact this.symm }
  let H : Subgroup (lf v).W :=
    { carrier := {w | (A.fin v).ρ w = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_mul, ha, hb, mul_one]
      one_mem' := map_one _
      inv_mem' := fun {w} hw => by
        simp only [Set.mem_ofPred_eq] at hw ⊢
        have := map_mul (A.fin v).ρ w⁻¹ w
        rw [inv_mul_cancel, map_one, hw, mul_one] at this
        exact this.symm }
  exact Subgroup.isOpen_mono (H₁ := H) (H₂ := S) (fun w hw => ker_sub hρ A hA σ hσ hfac i hi hw)
    (A.fin v).smooth

end loc
end ArtinGaloisProofs.ArtinFamilyOperations
