import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PowerSeriesLift
set_option autoImplicit false
open IsLocalRing MvPowerSeries
noncomputable section
namespace ArtinGaloisProofs.rk5_c

def mvPowerSeriesMapEquiv {O₁ O : Type} [CommRing O₁] [CommRing O] (σ : Type) (ι : O₁ ≃+* O) :
    MvPowerSeries σ O₁ ≃+* MvPowerSeries σ O :=
  RingEquiv.ofRingHom (MvPowerSeries.map ι.toRingHom) (MvPowerSeries.map ι.symm.toRingHom)
    (RingHom.ext fun x => MvPowerSeries.ext fun d => by simp)
    (RingHom.ext fun x => MvPowerSeries.ext fun d => by simp)

theorem mvPowerSeriesMapEquiv_apply {O₁ O : Type} [CommRing O₁] [CommRing O] (σ : Type) (ι : O₁ ≃+* O) (x : MvPowerSeries σ O₁) :
    mvPowerSeriesMapEquiv σ ι x = MvPowerSeries.map ι.toRingHom x := rfl

theorem mvPowerSeriesMapEquiv_symm_apply {O₁ O : Type} [CommRing O₁] [CommRing O] (σ : Type) (ι : O₁ ≃+* O)
    (x : MvPowerSeries σ O) : (mvPowerSeriesMapEquiv σ ι).symm x = MvPowerSeries.map ι.symm.toRingHom x := rfl

theorem cyclicShift_eq_rename {O : Type} [CommRing O] (m f : ℕ) [NeZero f] (y : ArtinGalois.FA.B0 O m f) :
    ArtinGalois.FA.cyclicVariableShift O m f y = rename (fun q : Fin m × ZMod f => (q.1, q.2 + 1)) y := rfl

theorem cyclicShift_mvPowerSeriesMapEquiv {O₁ O : Type} [CommRing O₁] [CommRing O] (m f : ℕ) [NeZero f] (ι : O₁ ≃+* O)
    (y : ArtinGalois.FA.B0 O₁ m f) : ArtinGalois.FA.cyclicVariableShift O m f (mvPowerSeriesMapEquiv _ ι y) = mvPowerSeriesMapEquiv _ ι (ArtinGalois.FA.cyclicVariableShift O₁ m f y) := by
  rw [cyclicShift_eq_rename, cyclicShift_eq_rename, mvPowerSeriesMapEquiv_apply, mvPowerSeriesMapEquiv_apply, rename_map]

theorem diag_map {O₁ O : Type} [CommRing O₁] [CommRing O] (m f : ℕ) [NeZero f] (ι : O₁ ≃+* O)
    (y : ArtinGalois.FA.B0 O₁ m f) : ArtinGalois.FA.diag O m f (mvPowerSeriesMapEquiv _ ι y) = mvPowerSeriesMapEquiv _ ι (ArtinGalois.FA.diag O₁ m f y) := by
  simp only [ArtinGalois.FA.diag, mvPowerSeriesMapEquiv_apply, rename_map]

theorem assemble {O O₁ : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [CommRing O₁]
    (ι : O₁ ≃+* O) {m0 m' m f : ℕ} [NeZero f] {R R' : Type} [CommRing R] [CommRing R'] [Algebra O₁ R]
    [Algebra O₁ R'] (u' : MvPowerSeries (Fin m0) O ≃+* R') (u : MvPowerSeries (Fin m') O ≃+* R)
    (hu' : ∀ o, u' (C (ι o)) = algebraMap O₁ R' o) (hu : ∀ o, u (C (ι o)) = algebraMap O₁ R o)
    (e' : R' ≃ₐ[O₁] ArtinGalois.FA.B0 O₁ m f) (E : R ≃ₐ[O₁] MvPowerSeries (Fin m) O₁)
    (sm : MvPowerSeries (Fin m0) O →ₐ[O] MvPowerSeries (Fin m') O) (L : R' →+* R)
    (hL : ∀ a, u (sm a) = L (u' a)) (sS : R' →+* R')
    (hγ : ∀ s, e' (sS s) = ArtinGalois.FA.cyclicVariableShift O₁ m f (e' s)) (hd : ∀ s, E (L s) = ArtinGalois.FA.diag O₁ m f (e' s)) :
    ∃ eg : MvPowerSeries (Fin m0) O ≃ₐ[O] ArtinGalois.FA.B0 O m' f, (∀ a, ArtinGalois.FA.diag O m' f (eg a) = sm a) ∧
      ∀ a, eg.symm (ArtinGalois.FA.cyclicVariableShift O m' f (eg a)) = u'.symm (sS (u' a)) := by
  let eB : MvPowerSeries (Fin m0) O ≃+* ArtinGalois.FA.B0 O m f := (u'.trans e'.toRingEquiv).trans (mvPowerSeriesMapEquiv _ ι)
  have heB : ∀ a, eB a = mvPowerSeriesMapEquiv _ ι (e' (u' a)) := fun _ => rfl
  have hCO : ∀ x : O, eB (algebraMap O _ x) = algebraMap O _ x := by
    intro x
    obtain ⟨o, rfl⟩ := ι.surjective x
    rw [heB]
    have h1 : (algebraMap O (MvPowerSeries (Fin m0) O) (ι o)) = C (ι o) := rfl
    rw [h1, hu', AlgEquiv.commutes, mvPowerSeriesMapEquiv_apply]
    show MvPowerSeries.map ι.toRingHom (C o) = C (ι o)
    rw [MvPowerSeries.map_C]
    rfl
  let eBa : MvPowerSeries (Fin m0) O ≃ₐ[O] ArtinGalois.FA.B0 O m f := AlgEquiv.ofRingEquiv hCO
  let χr : MvPowerSeries (Fin m) O ≃+* MvPowerSeries (Fin m') O :=
    ((mvPowerSeriesMapEquiv _ ι).symm.trans E.symm.toRingEquiv).trans u.symm
  have hχ : ∀ y, χr y = u.symm (E.symm ((mvPowerSeriesMapEquiv _ ι).symm y)) := fun _ => rfl
  have hCχ : ∀ x : O, χr (algebraMap O _ x) = algebraMap O _ x := by
    intro x
    obtain ⟨o, rfl⟩ := ι.surjective x
    rw [hχ, RingEquiv.symm_apply_eq]
    have h1 : (algebraMap O (MvPowerSeries (Fin m') O) (ι o)) = C (ι o) := rfl
    have h2 : (mvPowerSeriesMapEquiv (Fin m) ι).symm (algebraMap O (MvPowerSeries (Fin m) O) (ι o)) =
        algebraMap O₁ (MvPowerSeries (Fin m) O₁) o := by
      rw [mvPowerSeriesMapEquiv_symm_apply]
      show MvPowerSeries.map ι.symm.toRingHom (C (ι o)) = C o
      rw [MvPowerSeries.map_C]
      simp
    rw [h1, hu, h2, AlgEquiv.commutes]
  let χ : MvPowerSeries (Fin m) O ≃ₐ[O] MvPowerSeries (Fin m') O := AlgEquiv.ofRingEquiv hCχ
  obtain ⟨Ψ, hΨd, hΨg⟩ := lift (f := f) χ
  refine ⟨eBa.trans Ψ, fun a => ?_, fun a => ?_⟩
  · rw [AlgEquiv.trans_apply, hΨd]
    show χr (ArtinGalois.FA.diag O m f (eB a)) = sm a
    rw [heB, diag_map, ← hd, ← hL, hχ]
    simp
  · rw [AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply, ← hΨg, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_eq]
    show ArtinGalois.FA.cyclicVariableShift O m f (eB a) = eB (u'.symm (sS (u' a)))
    rw [heB, heB, cyclicShift_mvPowerSeriesMapEquiv, ← hγ, RingEquiv.apply_symm_apply]

end ArtinGaloisProofs.rk5_c
