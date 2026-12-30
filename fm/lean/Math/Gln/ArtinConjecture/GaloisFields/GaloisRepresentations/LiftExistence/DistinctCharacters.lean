import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.WeightShift
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

theorem seedDist (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) : SeedDist d9 := by
  have h9c : d9.Claims := ((hC.2.2.2.2 p d1 d2 d3 d4 d5 d6 d7 d8).2.2.2.2.2 d9).1
  have h7 := d3.ge7
  obtain ⟨σ0, hσ0, hE0⟩ := sigma0_ex (d3 := d3)
  have hinj := dist_inj (d8 := d8) hσ0
  refine ⟨fun x y hy hx0 => ?_, fun x y x' y' hy hy' hx0 hx'0 hne => ?_⟩
  · by_contra hcon
    push_neg at hcon
    have hxy : x = y := hinj (w_eq_of d9 hσ0 hE0 hcon)
    subst hxy
    exact ne_neg_self' h7 hx0 hy
  · by_contra hcon
    push_neg at hcon
    obtain ⟨t, htF, hts, hct⟩ := seed_onto d9 h9c 1
    have hωt : d2.ω t = 1 := by unfold I2.ω quad; rw [if_pos hts]
    have htk : t ∈ Gal d7.kk := CharactersWithLocalConditions.Gal_anti (frakK_le_compositum d9) htF
    have hEk : d2.E ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F :=
      (le_sup_left.trans le_sup_left : d2.E ≤ d2.k).trans (cmField_le_quadraticExtension d9)
    let W : ZMod p → ℚ := fun b => (d8.w (σ0.comp (d8.s (eIdx d8 b) : Qb →+* Qb)) : ℚ)
    have hW : Function.Injective W := fun a b h => (eIdx d8).injective (hinj (Int.cast_injective h))
    refine comb h7 hC.1 W hW hx0 hne (fun b => ?_)
    have hk := w_rel_of d9 (DworkFamily.CyclotomicCyclicStep.ind_comp hσ0 (t ^ b.val)) (fun z hz => by
      show σ0 ((t ^ b.val) z) = d3.j z
      rw [CharactersWithLocalConditions.mem_Gal.1 (CharactersWithLocalConditions.Gal_anti hEk (pow_mem htF _)) z hz]
      exact hE0 z hz) hcon
    rw [shift_w htk hct hωt, shift_w htk hct hωt, shift_w htk hct hωt, shift_w htk hct hωt, hy, hy',
      ZMod.natCast_zmod_val] at hk
    simp only [W, add_comm b]
    exact_mod_cast hk

end data
end ArtinGaloisProofs.B3pre1
