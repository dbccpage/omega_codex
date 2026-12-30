import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Weight
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryDescent.Integrality
import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentOldform
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.CyclicDescentOldform
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

theorem join (hO : OrdinarityDescends) (hB : BlocksDescend) : ArtinGalois.Fam.CyclicDescentLevel.CyclicDescentOldPoint := by
  unfold ArtinGalois.Fam.CyclicDescentLevel.CyclicDescentOldPoint ForallCyclicExtensionSetting
  intro _ hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbcm hSpl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbc htor hic nn hnn hnnle hok hU
  obtain ⟨μ, hμfin, hμv, hord⟩ := hO hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbcm hSpl hk g Q hg hQ
    hQa hgQ S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbc htor
  have hblk := hB hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbcm hSpl hk g Q hg hQ
    hQa hgQ S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbc htor
  have hu := ArtinGaloisProofs.CyclicDescentUnramified.cyclic_descent_unramified hH B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbcm hSpl hk g Q hg hQ hQa hgQ
    S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbc
  have hWeightRingProperties : WeightRingProperties := hH.2.2.2.1
  obtain ⟨χ, hχμ, hχδ, hχm, -⟩ := (hWeightRingProperties B (D.lev S h hq nn hnn) c).2.2.2.1 μ 1 hμfin IsOfFinOrder.one
  have hχχ : ∀ v, χ.χ v = atP μ v := by
    intro v
    ext x
    have e := χ.eq v x
    simp only [hχm, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one, hχμ] at e
    rw [← e]
    rfl
  have hlam : lamOf χ = basic (D.lev S h hq nn hnn) := by
    simp only [lamOf, basic, hχm, Nat.cast_zero, ite_self, add_zero]
  have hT : BaseChangeTowerProperties := hH.2.2.2.2.2.2.1
  have hK : D.K ≤ D'.K := ArtinGaloisProofs.F8R_T.hK Y.L
  have hWt : HasWt (basic D) φ := hasWt hT hK Y.L.reach hanc.2.2.1 hanc.2.1.1.2.2.1 hbc
  have hUnr : ∀ n : ℕ, ∀ w : RamanujanSelberg.Pl D.K, ¬ (D.lev S h hq nn hnn).LiesAbovePlaceSet₂ (↑S ∪ D.AuxiliaryPlaceSet₂ n) w → ArtinGalois.Aut.Unr w φ :=
    fun n w hw => unr_off S h hS hbc.2.2.1 hu w fun ⟨v, hv, h'⟩ => hw ⟨v, Or.inl hv, h'⟩
  have hForm : ∀ n : ℕ, (n ≠ 0 → ∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w (D.q i n) → Blk χ i n w φ) → IsForm n χ φ := by
    intro n hn
    refine ⟨hbc.1, fun x => by rw [hχδ, MonoidHom.one_apply], ?_, hUnr n, hU, ?_, fun i w h0 hw => hn h0 i w hw⟩
    · rw [hlam]; exact hWt
    · intro v w hw
      rw [hlam, hχχ]
      exact hord v w hw
  refine ⟨χ, ⟨hForm 0 fun h0 => absurd rfl h0, ?_⟩, ?_, hχδ, ?_⟩
  · filter_upwards [hblk] with n hn
    exact hForm n fun h0 i w hw => hn nn hnn χ hχδ i w h0 hw
  · rw [hχμ]; exact hμfin
  · have hμD : ∀ x : WeightGroup D, (μ x : Ql B.p) ∈ Oof B c.Ep := by
      intro x
      obtain ⟨x1, e⟩ := hμv x
      rw [e]
      have h1 := happ.1.2.2.2.1 (x1, 1)
      rw [map_one, Units.val_one, mul_one] at h1
      rw [← h1]
      exact hx' _
    have hμO : ∀ x, (χ.μ x : Ql B.p) ∈ Oof B c.Ep := by
      intro x
      rw [hχμ]
      exact hμD x
    exact coefficients_contain_values_of_baseChange (D := D.lev S h hq nn hnn) hWeightRingProperties hT hK Y.L.reach hs'.2.1 hχδ hμO happ.2.1 (fun t => hx' _) hbc
      (hint φ hinv hbc) fun n w => hUnr n w.1 w.2
end ArtinGaloisProofs.CyclicDescentOldform
