import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicForms.PBasisJets
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.FrobeniusCharacterisation
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusIndependence
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FrobeniusRank
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.FiniteOverAdjoin

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.Z

theorem existsUniquePBasisCoords_holds : ExistsUniquePBasisCoords := by
  intro k F _ _ _ _ p _ _ hF t ht f
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnp : ∀ g : F, g ^ p ≠ t := fun g hg => ht (hg ▸ DlogFrobeniusDerivation.differential_pow_charP (k := k) g)
  have hI := frobeniusNonPowerPowersIndepUnconditional_holds.{0} p F hp t hnp
  have hR := frobeniusRankLeImplication_holds.{0} p (finiteOverTranscendentalUnconditional_holds.{0} p) k F hp hF
  have hex : ∃ u : Fin p → F, IsPBasisExpansion p t f u := by
    obtain ⟨c, hc0, hc⟩ := hR (Fin.lastCases f (fun j : Fin p => t ^ (j : ℕ)))
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hc
    by_cases hl : c (Fin.last p) = 0
    · exfalso
      rw [hl, zero_pow hp0, zero_mul, add_zero] at hc
      have hz := hI (fun j => c (Fin.castSucc j)) hc
      apply hc0
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hl
      · exact congrFun hz j
    · refine ⟨fun j => -(c (Fin.castSucc j)) / c (Fin.last p), ?_⟩
      have key : ∑ j : Fin p, c (Fin.castSucc j) ^ p * t ^ (j : ℕ) = -(c (Fin.last p) ^ p * f) :=
        eq_neg_of_add_eq_zero_left hc
      have hlq : c (Fin.last p) ^ p ≠ 0 := pow_ne_zero _ hl
      have e : ∀ j : Fin p, (-(c (Fin.castSucc j)) / c (Fin.last p)) ^ p * t ^ (j : ℕ) =
          -(c (Fin.castSucc j) ^ p * t ^ (j : ℕ)) / c (Fin.last p) ^ p := by
        intro j
        rw [div_pow, neg_pow, neg_one_pow_char F p]
        ring
      unfold IsPBasisExpansion
      simp_rw [e]
      rw [← Finset.sum_div, Finset.sum_neg_distrib, key, neg_neg]
      field_simp
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, fun v hv => ?_⟩
  have h0 : ∑ s : Fin p, (v s - u s) ^ p * t ^ (s : ℕ) = 0 := by
    simp_rw [sub_pow_char, sub_mul]
    rw [Finset.sum_sub_distrib, ← hv, ← hu, sub_self]
  have := hI (fun s => v s - u s) h0
  funext s
  exact sub_eq_zero.mp (congrFun this s)

end G
end PadicSections
