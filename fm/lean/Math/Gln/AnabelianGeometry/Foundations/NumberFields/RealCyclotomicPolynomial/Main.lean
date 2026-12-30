import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
import Gln.AnabelianGeometry.Foundations.NumberFields.RealCyclotomicPolynomial.ReciprocalLift
noncomputable section
open Polynomial
namespace PadicSections.G.ArtinSchreierPicard

theorem MP_of (hG1 : PadicSections.G.SectionDatumSenTheory.G1) : CyclotomicMinimalPolynomial := by
  intro l m _ θ hl2 hm hθ
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hp : l.Prime := Fact.out
  obtain ⟨t, ht⟩ : ∃ t, l = 2 * t + 1 := hp.eq_two_or_odd'.resolve_left hl2
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have := hp.two_le; omega⟩
  have hpos : 0 < l ^ (m' + 1) := pow_pos hp.pos _
  have hint : IsIntegral ℚ_[l] θ := ⟨X ^ l ^ (m' + 1) - C 1, monic_X_pow_sub_C 1 hpos.ne', by simp [hθ.pow_eq_one]⟩
  have hθ0 : θ ≠ 0 := hθ.ne_zero hpos.ne'
  have hF : IntermediateField.adjoin ℚ_[l] {θ} = PadicSections.G.SectionDatumSenTheory.PadicCyclotomicLayer l (m' + 1) := by
    unfold PadicSections.G.SectionDatumSenTheory.PadicCyclotomicLayer
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin _ _ (show θ ^ l ^ (m' + 1) = 1 from hθ.pow_eq_one)
    · refine IntermediateField.adjoin_le_iff.mpr fun z hz => ?_
      have : NeZero (l ^ (m' + 1)) := ⟨hpos.ne'⟩
      obtain ⟨i, -, rfl⟩ := hθ.eq_pow_of_pow_eq_one hz
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ_[l] θ) i
  have hdeg : (minpoly ℚ_[l] θ).natDegree = l ^ m' * (l - 1) := by
    rw [← IntermediateField.adjoin.finrank hint, hF]; exact ((hG1 l).1 m' θ hθ).2.2
  have hΦθ : aeval θ (cyclotomic (l ^ (m' + 1)) ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hθ.isRoot_cyclotomic hpos
  have hA : (cyclotomic (l ^ (m' + 1)) ℤ).map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) ((cyclotomic.monic _ ℤ).map _) ?_ ?_
    · exact minpoly.dvd ℚ_[l] θ (by rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hΦθ)
    · rw [(cyclotomic.monic _ ℤ).natDegree_map, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp, hdeg]
  have hPm := PadicSections.G.CyclotomicSum.P_monic t' (l ^ m') (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
  have hPc : aeval (θ + θ⁻¹) (PadicSections.G.CyclotomicSum.P (t' + 1) (l ^ m')) = 0 :=
    PadicSections.G.ReciprocalLift.gen l (t' + 1) m' hp ht θ θ⁻¹ (mul_inv_cancel₀ hθ0) hΦθ
  have hcint : IsIntegral ℚ_[l] (θ + θ⁻¹) :=
    ⟨_, hPm.1.map (algebraMap ℤ ℚ_[l]), by rw [← aeval_def, aeval_map_algebraMap]; exact hPc⟩
  refine ⟨hA, PadicSections.G.CyclotomicSum.P (t' + 1) (l ^ m'), hPm.1, ?_, PadicSections.G.ReciprocalLift.dvd l (t' + 1) m' hp ht⟩
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hcint) (hPm.1.map _)
    (minpoly.dvd ℚ_[l] _ (by rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hPc)) ?_
  obtain ⟨R, hRm, hRd, hRe⟩ := PadicSections.G.ReciprocalLift.low (minpoly ℚ_[l] (θ + θ⁻¹)) (minpoly.monic hcint) θ hθ0
  have hdvd : minpoly ℚ_[l] θ ∣ R := minpoly.dvd ℚ_[l] θ (by rw [hRe, minpoly.aeval, mul_zero])
  have h1 := natDegree_le_of_dvd hdvd hRm.ne_zero
  rw [hRd, hdeg, show l - 1 = 2 * (t' + 1) by omega] at h1
  rw [hPm.1.natDegree_map, hPm.2]
  nlinarith

end PadicSections.G.ArtinSchreierPicard
