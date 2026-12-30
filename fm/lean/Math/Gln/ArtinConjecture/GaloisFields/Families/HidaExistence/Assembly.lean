import Gln.ArtinConjecture.GaloisFields.Families.HidaExistence.LargeLevel
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HidaGeneralisedEigenvectors
open ArtinGalois.Fam
open DworkFamily.St (Ql)
set_option genInjectivity false
set_option genSizeOf false

set_option maxHeartbeats 800000 in
theorem twistedNonvanishingTowers : ArtinGalois.Fam.HidaExistenceSeparation.HidaFamilyExistence := by
  unfold ArtinGalois.Fam.HidaExistenceSeparation.HidaFamilyExistence
  intro _ hH h13 h13o hD B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hy
  obtain ⟨hUp, hO, hS, hDn, hFk, hroots, hnorm2⟩ := hH
  obtain ⟨H, C, hG, h0, h9⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hG
  obtain ⟨hyO, hygood, hχ, hyEv, ⟨fs, hfs, hlim⟩, hyInv⟩ := hy
  set yT : bT D c →+* Ql B.p := y.comp (Z.bT.comp 𝓕.π) with hyT
  have hgT : C.Good yT := hygood
  have hOv : LiesOverCharacter χ yT := ⟨y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)), hyEv, fun s x hx => by
    simp only [hyT, RingHom.coe_comp, Function.comp_apply]
    rw [𝓕.compat s x hx]⟩
  obtain ⟨h73a, h73b⟩ := hUp.f73 B D c H C h0 χ yT hχ hOv hgT.2.1.1.2.1
  obtain ⟨Fs', ⟨f', hf', hlim'⟩, hFs'⟩ := h73b hgT
  have hocc : ∀ (n : ℕ) (φ : RamanujanSelberg.G D.K D.N → ℂ) (g : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsForm n χ φ → EvF n χ φ g →
      C.OccursInDegree D.β (g.comp (prT D c n)) := fun n φ g hF hE =>
    (h0.form n χ φ g _ hχ hF (ArtinGaloisProofs.F8F_rec.sph_of_form hF) hE rfl).2.1
  have heq : ∀ᶠ n in NatHyperfilter₂, fs n = f' n := h73a hgT.2.1.1 fs f'
    (hfs.mono fun n h => ⟨h.2.1, hocc n _ _ h.1 h.2⟩) (hf'.mono fun n h => ⟨h.2.1, hocc n _ _ h.1 h.2⟩) hlim hlim'
  obtain ⟨fb, hfb, huniq⟩ := (hS B D c).2.2.2.2.2.1 b
  set x : WeightIwasawaAlgebra D b.c' →+* Ql B.p := y.comp Z.bB with hx
  have hxf : x.comp fb = y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)) := RingHom.ext fun s => by
    show y (Z.bB (fb s)) = y (Z.bT (algebraMap _ _ s))
    rw [Over.bT, RingHom.comp_apply, hZ.1 fb hfb s]
    rfl
  have hEvx : EvSr χ (x.comp fb) := hxf ▸ hyEv
  obtain ⟨a0, ha0⟩ := lev_large b
  have hP : ∀ᶠ n in NatHyperfilter₂, a0 ≤ n ∧ 1 ≤ n ∧ IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (fs n) ∧ IsInv (Fs n) ∧
      C.Good ((fs n).comp (prT D c n)) := by
    have hge : ∀ᶠ n in NatHyperfilter₂, a0 + 1 ≤ n :=
      (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (Filter.eventually_ge_atTop _)
    filter_upwards [hge, hfs, hyInv, heq, hFs', hf'] with n hn h1 h2 h3 h4 h5
    refine ⟨by omega, by omega, h1.1, h1.2, h2, ?_⟩
    rw [h3]
    exact h4.2.2 (f' n) h5.2
  have hA : ∀ n, (a0 ≤ n ∧ 1 ≤ n ∧ IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (fs n) ∧ IsInv (Fs n) ∧
      C.Good ((fs n).comp (prT D c n))) →
      ∃ Zn : Over b (AbstractLevelHeckeAlgebra D c n), IsHida C.loci n Zn ∧ Module.finrank (WeightIwasawaAlgebra D b.c') Zn.Z ≤ C.rk n D.β ∧
        ∃! yn : Zn.bar →+* Ql B.p, FormLiesOnHidaFamily Zn x χ (Fs n) yn := by
    rintro n ⟨ha, hn, hF, hE, hI, hG⟩
    refine hida_at hUp hS C h0 𝓕.ok.1 𝓕.ok.2 b (ha0 n ha) fb hn hfb huniq χ (Fs n) (fs n) x hχ hF hI hE hG ?_
    intro σ
    exact ((((hS B D c).2.2.1 χ).2 n hF.2.1).2 (x.comp fb) ((fs n).comp (algebraMap _ _)) hEvx hE.1 σ).symm
  obtain ⟨R, hR⟩ := h0.rankBounded
  let Zn : ∀ n, Over b (AbstractLevelHeckeAlgebra D c n) := fun n => if h : (a0 ≤ n ∧ 1 ≤ n ∧ IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (fs n) ∧
      IsInv (Fs n) ∧ C.Good ((fs n).comp (prT D c n))) then Classical.choose (hA n h) else overDef b fb n
  have key : ∀ n (hn : a0 ≤ n ∧ 1 ≤ n ∧ IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (fs n) ∧ IsInv (Fs n) ∧
      C.Good ((fs n).comp (prT D c n))), Zn n = Classical.choose (hA n hn) := fun n hn => dif_pos hn
  refine ⟨Zn, ⟨R D.β, ?_⟩, ?_⟩
  · filter_upwards [hP] with n hn
    rw [key n hn]
    obtain ⟨h1, h2, -⟩ := Classical.choose_spec (hA n hn)
    exact ⟨h1, h2.trans (hR n D.β)⟩
  · unfold ArtinGalois.Fam.HidaExistenceSeparation.Cap
    filter_upwards [hP] with n hn
    rw [key n hn]
    exact (Classical.choose_spec (hA n hn)).2.2

end ArtinGaloisProofs.HidaGeneralisedEigenvectors
