import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.NormValues
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DepthRestriction.PrincipalUnitPowers
import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.NormPrincipalUnits
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.depthResZ

theorem deg_conj {x : LocalCorrespondence.LF} (w g : x.W) : LocalCorrespondence.LF.deg (w * g * w⁻¹) = LocalCorrespondence.LF.deg g := by
  show ((w * g * w⁻¹ : x.W).1.2).toAdd = (g.1.2).toAdd
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv]
  ring

theorem t_isom {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (hAN : ArtinGalois.LocalClassFieldConductor.ArtinReciprocityCommutesWithNorm) {x y : LocalCorrespondence.LF} (jy : LocalCorrespondence.Ext x y) {n : ℕ} (hn : 0 < n) (hdeg : jy.deg = n)
    (hq : y.q = x.q ^ n) (w : x.W) (t : y.K →+* y.K) (ht : Continuous t) (hs : Function.Surjective t)
    (hcomm : ∀ c, WeilConjugationTransport jy w (algebraMap y.K y.Kb c) = algebraMap y.K y.Kb (t c)) (c : y.K) : ‖t c‖ = ‖c‖ := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
  obtain ⟨k, hk⟩ := (hL.1 y).1 (Units.mk0 c hc)
  obtain ⟨g0, hg0, -⟩ := hT.llc.2.1.2.1 x y jy k
  have hdg0 := ArtinGaloisProofs.SmallnessUnderOperations.deg_im jy hq hg0
  have hdiv : (n : ℤ) ∣ LocalCorrespondence.LF.deg (w * g0 * w⁻¹) := by rw [deg_conj, hdg0]; exact dvd_mul_right _ _
  obtain ⟨k', hk'⟩ := ArtinGaloisProofs.SmallnessUnderOperations.im_ex hT.llc jy hn hdeg hq hdiv
  have hkk := reciprocity_conj_equivariant_of_aut hL hAN jy w t ht hs hcomm g0 k k' hg0 hk'
  rw [hk, Units.val_mk0] at hkk
  have hdk' := ArtinGaloisProofs.SmallnessUnderOperations.deg_im jy hq hk'
  rw [deg_conj, hdg0] at hdk'
  have hdd : LocalCorrespondence.LF.deg k' = LocalCorrespondence.LF.deg k := by
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact (mul_left_cancel₀ hn' hdk').symm
  rw [← hkk, (hL.1 y).2.1 k', hdd, ← (hL.1 y).2.1 k, hk, Units.val_mk0]

end ArtinGaloisProofs.depthResZ
