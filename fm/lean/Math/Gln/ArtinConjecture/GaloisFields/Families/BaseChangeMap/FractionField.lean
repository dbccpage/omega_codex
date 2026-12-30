import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.ClassicalPointInjectivity
import Gln.ArtinConjecture.GaloisFields.Families.BaseChangeMap.Kernel
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFractionField
open ArtinGalois.Fam

theorem fin_tt [CanP] (hUp : Up) (hAF : FamilyThroughAnchorTheorems) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, hfin, -⟩ := (hAF B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hfin

end ArtinGaloisProofs.HeckeFractionField

open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.CyclicDescentUnramified
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.CyclicDescentHeckeAlgebra.pFrac_holds : ArtinGalois.Fam.CyclicDescentHeckeAlgebra.BaseChangeMapFractionField := by
  unfold ArtinGalois.Fam.CyclicDescentHeckeAlgebra.BaseChangeMapFractionField
  intro _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hY hk g Q hg hQ hQa hgQ S h hq hS hμ χ' x' φ'
    hanc happ hQx hx' hint φ hφ hbc' hunr nn hnn hok hχ hnnS 𝔊1 hcan 𝓕 t ht hb hker hkQ
  obtain ⟨hUp, hIns, hO, hSS, hDen, hAF, hTow, hFd, h7b, hlev, h91, h92, h101, h120, h121a, hdesc, heul⟩ := hH
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨-, -, hspl⟩ := h120 B D D' c A A' (B.p ^ k) Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc
  obtain ⟨⟨hNZ, m, e', e, -, hediag⟩, -⟩ := hspl hY
  have hsurj : Function.Surjective (Y.L.sm c) := by
    intro z
    obtain ⟨y, hy⟩ := ArtinGaloisProofs.r14_t.diag_surj c.O m (B.p ^ k) (e z)
    refine ⟨e'.symm y, e.injective ?_⟩
    rw [hediag, AlgEquiv.apply_symm_apply, hy]
  have hSr : ∀ s, ∃ r, t r = algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) 𝓕.TT s := by
    intro s
    obtain ⟨s', rfl⟩ := hsurj s
    exact ⟨algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT s', ht.1 s'⟩
  obtain ⟨hSd, hSn, hSi, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.srRing (D := D.lev S h hq nn hnn) (c := c) hO hSS
  haveI := hSd
  haveI := hSn
  haveI := hSi
  haveI := ArtinGaloisProofs.HeckeFractionField.fin_tt hUp hAF 𝓕
  obtain ⟨h0, hx0h, hbcp⟩ := hb
  have hh0 : h0 ≠ 0 := fun e0 => hx0h (by rw [e0, map_zero])
  obtain ⟨k2, hk2, hdv2⟩ := ArtinGaloisProofs.HeckeFractionField.dvd_sr 𝓕 hh0
  obtain ⟨k1, hk1, hk1e⟩ := ArtinGaloisProofs.HeckeFractionField.good_et hUp hAF 𝓕
  obtain ⟨χ, hχf, x, hx, hxk⟩ :=
    ArtinGaloisProofs.HeckeFractionField.exists_char hO hSS hDen (D.lev S h hq nn hnn) c (k1 * k2) (mul_ne_zero hk1 hk2)
  rw [map_mul] at hxk
  obtain ⟨het, hgood⟩ := hk1e x (left_ne_zero_of_mul hxk)
  have hdiv : ∀ y : 𝓕.TT →+* Ql B.p, y.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) 𝓕.TT) = x →
      y (algebraMap _ _ h0) ≠ 0 := by
    intro y hy e0
    obtain ⟨q2, hq2⟩ := hdv2
    apply right_ne_zero_of_mul hxk
    rw [← hy, RingHom.comp_apply]
    show y (algebraMap 𝓕.A 𝓕.TT (algebraMap _ 𝓕.A k2)) = 0
    rw [hq2, map_mul, map_mul, e0, zero_mul]
  have hcl : ∀ y : 𝓕.TT →+* Ql B.p, y.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c) 𝓕.TT) = x → 𝓕.Cl χ y :=
    fun y hy => ⟨hgood y hy, hχf, by rw [hy]; exact hx⟩
  exact ArtinGaloisProofs.HeckeFractionField.frac_range hFd (ArtinGaloisProofs.HeckeFractionField.alg_inj 𝓕) t hSr x het
    fun y y' hy hy' he => ArtinGaloisProofs.HeckeFractionField.sep_pts hUp hIns hSS hAF 𝓕 𝓕' t (ArtinGaloisProofs.F8T_form.reach_le Y.L.reach)
      (fun φ₁ φ₂ φ'' i1 i2 b1 b2 => (hdesc B D D' A A' k Y).2 φ₁ φ₂ φ'' i1 i2 b1 b2) h0 hbcp
      (hcl y hy) (hcl y' hy') (hdiv y hy) (hdiv y' hy') he
