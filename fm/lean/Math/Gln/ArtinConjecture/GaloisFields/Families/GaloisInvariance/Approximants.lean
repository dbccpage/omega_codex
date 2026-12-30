import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.Component
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentGaloisAction
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem part2 [CanP] (hUp : Up) (hS : WeightRingProperties) {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)
    (hC : C.FamilyComplexHypotheses) {g : AbsGaloisRat} (hg : GalK D g) (hgE : g ∈ Gal B.E) {y : bT D c →+* Ql B.p} (hinv : InvAt g y)
    {χ : Arith D} (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (hμ : IsOfFinOrder χ.μ) (hsimp : C.Simple D.β y)
    (hlim : LimOf χ y Fs) : ∀ᶠ n in NatHyperfilter₂, IsGaloisConjugateForm g (Fs n) (Fs n) := by
  have hov := overS_of_lim hS hlim hμ
  have hocc := ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C hUp.occurringPointsClosed₂ hC χ y Fs hμ hlim
  obtain ⟨f, hf, hl⟩ := hlim
  have h73 := (hUp.f73 B D c H C hC χ y hμ hov hocc).1 hsimp f (fun n => (f n).comp (ArtinGaloisProofs.f7_71.heckeGaloisAction n hg)) ?_ ?_ hl ?_
  · filter_upwards [h73, hf] with n he hn
    obtain ⟨hF, hE⟩ := hn
    exact conjugate_self_of_evaluation_fixed hF (ArtinGaloisProofs.F8F_rec.sph_of_form hF) hE hg hgE he.symm
  · filter_upwards [hf] with n hn
    obtain ⟨hF, hE⟩ := hn
    exact ⟨hE.1, (hC.form n χ (Fs n) (f n) _ hμ hF (ArtinGaloisProofs.F8F_rec.sph_of_form hF) hE rfl).2.1⟩
  · filter_upwards [hf] with n hn
    obtain ⟨hF, hE⟩ := hn
    have ea : ((f n).comp (ArtinGaloisProofs.f7_71.heckeGaloisAction n hg)).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) =
        (f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) :=
      RingHom.ext fun s => congrArg (f n) (ArtinGaloisProofs.f7_71.heckeGaloisAction_algebraMap hg s)
    refine ⟨ea ▸ hE.1, ?_⟩
    have := ArtinGaloisProofs.f7_71.occurs_comp_heckeGaloisAction C hC (f n) (ArtinGaloisProofs.f7_71.galK_inv hg) (hC.form n χ (Fs n) (f n) _ hμ hF (ArtinGaloisProofs.F8F_rec.sph_of_form hF) hE rfl).2.1
    have e : ∀ a (ha : GalK D a), a = g → ArtinGaloisProofs.f7_71.heckeGaloisAction (c := c) n ha = ArtinGaloisProofs.f7_71.heckeGaloisAction n hg :=
      fun a ha e => by subst e; rfl
    rwa [e _ _ (inv_inv g)] at this
  · intro t
    have h := hl (ArtinGaloisProofs.EtaleComponentOfUnibranch.levelwiseGaloisAction hg t)
    rw [hinv t _ (ArtinGaloisProofs.EtaleComponentOfUnibranch.actRel_levelwiseGaloisAction hg t)] at h
    exact h

end ArtinGaloisProofs.DescentGaloisAction
