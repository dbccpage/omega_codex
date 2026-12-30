import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.ProbeConstruction

namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : LimitField p} {χ : C.UnitValuedFunctions}

theorem Char.isRichPrimeClass_moves (hL : Reached D L) (hχ : C.IsChar' L χ) (n : C.Nondeg L χ) :
    System.IsRichPrimeClass L.toSubgroup fun q => C.Moves L χ q.w := by
  obtain ⟨S, hS, e⟩ : ∃ S, IsLevel L S ∧ ∀ z ∈ ramKer L S, z ∈ D.Kω → χ z = 1 := by
    rcases hχ with ⟨S, f, h⟩ | ⟨-, S, f, h⟩ <;> exact ⟨S, h.level, fun z hz hω => by
      simpa [cl_eq_one_of_mem_ramKer hz, om_eq_one_of_mem hω] using (h.eq z (ramKer_le L S hz)).symm⟩
  refine .isRichPrimeClass_of_frobenius_mem (.of_dense (Thick.iInter (thick_wt hL.le_K hL.rot_surj hχ n)).dense) hS fun a ha hl q d _ _ hz =>
    ⟨q.φ ^ (2 * p), pow_mem d.isFrob.mem_D _, L.toSubgroup.pow_mem d.isFrob.1 _, pow_mem_K1 (hL.le_K d.isFrob.1), fun j => ?_⟩
  have k := Setting.PointWeights.wt_ramKer (D := D) (ramKer_mono hL.le_K hS.2 hz)
  rw [wt_eq, ← mul_inv_cancel_left a q.φ, wt_mul_pow hL.le_K hχ hl (ramKer_le L S hz) (k 0).1, Finset.prod_eq_one, mul_one]
  · exact (Set.mem_iInter.1 ha j).2
  · simp [Char.wt, e _ hz (D.K1_le_Kω (k 0).1), show ∀ j, D.ξ j (a⁻¹ * q.φ) = 1 from fun j => congrArg Prod.fst (k j).2]

end ArtinSoluble.G
