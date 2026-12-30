import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinOperations.LocalSmoothness
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Polynomial NumberField
noncomputable section
namespace ArtinGaloisProofs.ArtinFamilyOperations
open DworkFamily.St (Qb AbsGaloisRat Fld Gal)
open LocalCorrespondence (lf WD)

section fam
variable {F : Fld} [NumberField F] {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}

theorem cc_conj {d : ℕ} {σ : AbsGaloisRat → GL (Fin d) ℂ} (hσ : ArtinGalois.Aut.ArtinRep F σ) (w : InfinitePlace F) (hw : w.IsReal)
    {c c0 : AbsGaloisRat} {j j0 : Qb →+* ℂ} (hc : c ∈ Gal F) (hcj : ∀ z, j (c z) = star (j z))
    (hwj : w = InfinitePlace.mk (j.comp (algebraMap F Qb))) (hc0 : c0 ∈ Gal F)
    (hcj0 : ∀ z, j0 (c0 z) = star (j0 z)) (hwj0 : w = InfinitePlace.mk (j0.comp (algebraMap F Qb))) :
    (σ c).val.charpoly.roots = (σ c0).val.charpoly.roots := by
  obtain ⟨τ, hτ⟩ := exists_lift j0 j
  have hφ : j0.comp (algebraMap F Qb) = j.comp (algebraMap F Qb) := by
    have hr : NumberField.ComplexEmbedding.IsReal (j.comp (algebraMap F Qb)) :=
      InfinitePlace.isReal_mk_iff.1 (hwj ▸ hw)
    rcases InfinitePlace.mk_eq_iff.1 (hwj.symm.trans hwj0) with h | h
    · exact h.symm
    · rw [← h]; exact NumberField.ComplexEmbedding.isReal_iff.1 hr
  have hτF : τ ∈ Gal F := (mem_gal τ).2 fun a => j0.injective (by
    rw [hτ]; exact (RingHom.congr_fun hφ a).symm)
  have hrel : c = τ⁻¹ * c0 * τ⁻¹⁻¹ := by
    rw [inv_inv]
    refine AlgEquiv.ext fun x => ?_
    have : τ (c x) = c0 (τ x) := j0.injective (by rw [hτ, hcj, hcj0, hτ])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  refine inv_roots _ _ (rho_inv hσ hc hcj) (rho_inv hσ hc0 hcj0) rfl ?_
  rw [hrel, tr_conj_rho hσ (inv_mem hτF) hc0]

theorem mkFam (hρ : ArtinGalois.Aut.ArtinRep F ρ) (A : ArtinGalois.Par.Fam F) (hA : ArtinGalois.Par.OfArtin F ρ A) {d : ℕ}
    (σ : AbsGaloisRat → GL (Fin d) ℂ) (hσ : ArtinGalois.Aut.ArtinRep F σ)
    (hfac : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ρ g = ρ h → σ g = σ h) : ∃ B : ArtinGalois.Par.Fam F, ArtinGalois.Par.OfArtin F σ B := by
  classical
  choose iv hiv using fun v : RamanujanSelberg.Pl F => exists_over v
  choose cw jw hcw hcjw hwjw using fun (w : InfinitePlace F) (hw : w.IsReal) => exists_cc F w hw
  let B : ArtinGalois.Par.Fam F :=
    { n := d
      fin := fun v => weilDeligneOfGaloisRep (iv v) (hiv v) σ hσ (mk_smooth hρ A hA σ hσ hfac (iv v) (hiv v))
      re := fun w hw => (σ (cw w hw)).val.charpoly.roots.map f0
      co := fun _ _ => Multiset.replicate d ((0 : ℤ), (0 : ℂ))
      dimR := fun w hw => by
        rw [Multiset.map_map]
        have : ((fun c : SymmetricPowerDeduction.RI × ℝ => SymmetricPowerDeduction.RI.dim c.1) ∘ f0) = fun _ => 1 := by
          funext z; simp [f0, SymmetricPowerDeduction.RI.dim]
        rw [this, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, roots_card]
      dimC := fun _ _ => Multiset.card_replicate _ _
      unr := by
        filter_upwards [A.unr] with v hv
        refine ⟨rfl, (inv_top _).2 fun w hw => ?_⟩
        exact ker_sub hρ A hA σ hσ hfac (iv v) (hiv v) ((inv_top _).1 hv.2 w hw) }
  refine ⟨B, rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro v i' hi'
    refine ⟨rfl, fun w g hg => ?_⟩
    obtain ⟨τ, hτ, hτi⟩ := over_conj (hiv v) hi'
    have himg : RegularReciprocity.St.IsWeilGroupImage (iv v) w (τ * g * τ⁻¹) := fun x => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτi, hg, ← hτi, ← AlgEquiv.mul_apply, mul_inv_cancel,
        AlgEquiv.one_apply]
    show ((σ (gw (iv v) w)).val).trace = _
    rw [img_unique (img_gw _ w) himg, tr_conj_rho hσ hτ (img_gal hi' hg)]
  · intro w hw c j hc hcj hwj
    show (σ (cw w hw)).val.charpoly.roots.map f0 = _
    rw [cc_conj hσ w hw (hcw w hw) (hcjw w hw) (hwjw w hw) hc hcj hwj]
    rfl
end fam
end ArtinGaloisProofs.ArtinFamilyOperations
