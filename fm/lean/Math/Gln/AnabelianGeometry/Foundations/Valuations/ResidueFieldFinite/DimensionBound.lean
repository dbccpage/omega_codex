import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldFinite.LinearIndependence

namespace PadicSections
namespace G

open B Polynomial

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_mul_aeval_eq_aeval_of_mem_adjoin {z : K} (c : IntermediateField.adjoin ka {z}) :
    ∃ p q : ka[X], aeval z q ≠ 0 ∧ (c : K) * aeval z q = aeval z p := by
  by_cases hc : c = 0
  · exact ⟨0, 1, by simp, by simp [hc]⟩
  · obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := ka) (c : K)).1 c.2
    have hs : aeval z s ≠ 0 := by
      intro hs0
      apply hc
      ext
      simp [hrs, hs0]
    exact ⟨r, s, hs, by rw [hrs]; field_simp⟩

theorem card_le_finrank_adjoin_of_linearIndependent (V : HPlace ka K) {z : K} (hz0 : z ≠ 0) (hzm : V.1.valuation z < 1)
    [FiniteDimensional (IntermediateField.adjoin ka {z}) K]
    (s : Finset (V.ring ⧸ PlaceMaximalSubmodule V)) (hs : LinearIndependent ka (fun i : s => (i : V.ring ⧸ PlaceMaximalSubmodule V))) :
    s.card ≤ Module.finrank (IntermediateField.adjoin ka {z}) K := by
  classical
  by_contra hlt
  push Not at hlt
  have hsurj := Submodule.Quotient.mk_surjective (PlaceMaximalSubmodule V)
  let v : s → V.ring := fun i => (hsurj (i : V.ring ⧸ PlaceMaximalSubmodule V)).choose
  have hv : ∀ i, (Submodule.Quotient.mk (v i) : V.ring ⧸ PlaceMaximalSubmodule V) = i :=
    fun i => (hsurj (i : V.ring ⧸ PlaceMaximalSubmodule V)).choose_spec
  have hnli : ¬ LinearIndependent (IntermediateField.adjoin ka {z}) (fun i : s => (v i : K)) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.1 hnli
  choose p q hq hpq using fun i => exists_mul_aeval_eq_aeval_of_mem_adjoin (c i)
  let D : K := ∏ k, aeval z (q k)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hq k
  let P : s → ka[X] := fun i => p i * ∏ k ∈ Finset.univ.erase i, q k
  have hP : ∀ i, aeval z (P i) = (c i : K) * D := by
    intro i
    simp only [P, D, map_mul, map_prod, ← hpq i, mul_assoc]
    rw [Finset.mul_prod_erase Finset.univ (fun k => aeval z (q k)) (Finset.mem_univ i)]
  have hrel : ∑ i, aeval z (P i) * (v i : K) = 0 := by
    simp only [hP]
    have hc' : ∑ i, (c i : K) * (v i : K) = 0 := by
      simpa [Algebra.smul_def] using hc
    calc ∑ i, (c i : K) * D * (v i : K) = D * ∑ i, (c i : K) * (v i : K) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc', mul_zero]
  have hPj : P j ≠ 0 := by
    intro h0
    have := hP j
    rw [h0, map_zero] at this
    exact mul_ne_zero (fun h => hj (Subtype.ext h)) hD this.symm
  have hli : LinearIndependent ka (fun i => (Submodule.Quotient.mk (v i) : V.ring ⧸ PlaceMaximalSubmodule V)) := by
    simpa only [hv] using hs
  exact sum_aeval_mul_ne_zero_of_linearIndependent V hz0 hzm v hli (∑ i, (P i).natDegree) P
    (fun i => Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) ⟨j, hPj⟩ hrel

theorem finiteDimensional_quotient_placeMaximalSubmodule (V : HPlace ka K) {z : K} (hz0 : z ≠ 0) (hzm : V.1.valuation z < 1)
    [FiniteDimensional (IntermediateField.adjoin ka {z}) K] :
    FiniteDimensional ka (V.ring ⧸ PlaceMaximalSubmodule V) := by
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt (rank_le (card_le_finrank_adjoin_of_linearIndependent V hz0 hzm)) (Cardinal.natCast_lt_aleph0)

end G
end PadicSections
