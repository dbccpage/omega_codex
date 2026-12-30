import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.NonabelianDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem nonAbS_congr' {B : Base} {K : Fld} [NumberField K] {n : ℕ} {H H' : RamanujanSelberg.Pl K → (Ql B.p)[X]}
    (h : NonAbS n H) (he : ∀ᶠ w in cofinite, H' w = H w) : NonAbS n H' := by
  obtain ⟨w, α, hw, h1, h2⟩ := h
  refine ⟨w, α, hw, ?_, h2⟩
  have ht : Tendsto w atTop cofinite := Nat.cofinite_eq_atTop ▸ hw.1.tendsto_cofinite
  filter_upwards [h1, ht.eventually he] with m hm hm'
  rw [hm', hm]

theorem qNonAb : ArtinGalois.Fam.CyclicDescentLevel.QNonAb := by
  unfold ArtinGalois.Fam.CyclicDescentLevel.QNonAb ForallCyclicExtensionSetting
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨-, -, -, -, ⟨H', hsys', hnab'⟩, -⟩ := hanc
  have l7b : L7b := hyp.2.2.2.2.2.2.2.2.1
  have hKK : D.K ≤ D'.K := Y.hK ▸ le_sup_left
  have h2 : NonAbS B.p (ArtinGaloisProofs.HeckePolysInterpolate.sphericalHeckePolynomial B φ') := by
    refine nonAbS_congr' hnab' ?_
    filter_upwards [hsys'] with w ⟨a, ha, hH⟩
    rw [hH, ArtinGaloisProofs.HeckePolysInterpolate.sphericalHeckePolynomial_eq B hbcφ.2.1.ne ha]
  exact ⟨ArtinGaloisProofs.HeckePolysInterpolate.sphericalHeckePolynomial B φ, ArtinGaloisProofs.HeckePolysInterpolate.sysOf_sphericalHeckePolynomial B hbcφ.1.ne hbcφ.2.2.1,
    ArtinGaloisProofs.HeckePolysInterpolate.nonAb_down l7b hKK φ φ' hbcφ h2⟩

end ArtinGaloisProofs.CyclicDescentLevel
