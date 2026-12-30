import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.DiagonalCondition.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharFormalGroup
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {𝔠 : Cond F}

theorem coef_prime : (Ideal.span {r : O | 𝔠.modp ∧ ¬ IsUnit r}).IsPrime := by
  by_cases m : 𝔠.modp
  · rw [show {r : O | 𝔠.modp ∧ ¬ IsUnit r} = maximalIdeal O from Set.ext fun r => by simp [m, mem_nonunits_iff], Ideal.span_eq]
    exact (maximalIdeal.isMaximal O).isPrime
  · rw [show {r : O | 𝔠.modp ∧ ¬ IsUnit r} = ∅ from Set.ext fun r => by simp [m], Ideal.span_empty]
    exact Ideal.isPrime_bot

theorem isPrime_Ld (hV : 𝔠.Valid n) (f1 : F.F1) : (DiagonalPartIdeal O n 𝔠).IsPrime := by
  obtain ⟨a, π, hb, -, -⟩ := exists_iso (O := O) hV f1
  have := coef_prime (O := O) (𝔠 := 𝔠)
  have := (RingEquiv.ofBijective π hb).symm.toMulEquiv.isDomain
  exact (Ideal.Quotient.isDomain_iff_prime _).1 this

theorem t_mem_Ld_iff (hV : 𝔠.Valid n) (f1 : F.F1) (j : Fin n) : (uL O F n).t j ∈ DiagonalPartIdeal O n 𝔠 ↔ j.1 ∈ 𝔠.zero := by
  refine ⟨fun h => ?_, fun h => Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j h))⟩
  by_contra hj
  obtain ⟨a, π, hb, -, ht⟩ := exists_iso (O := O) hV f1
  obtain ⟨i, hi⟩ := ht j hj
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h] at hi
  have h0 := (injective_iff_map_eq_zero π).1 hb.1 _ hi
  have := coef_prime (O := O) (𝔠 := 𝔠)
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h0
  simp [MvPowerSeries.coeff_X] at this

theorem scalar_mem (hV : 𝔠.Valid n) (f1 : F.F1) (m : ¬ 𝔠.modp) {r : O} (h : algebraMap O (𝕃 O F n) r ∈ DiagonalPartIdeal O n 𝔠) : r = 0 := by
  obtain ⟨a, π, hb, hC, -⟩ := exists_iso (O := O) hV f1
  have := hC r
  rw [Ideal.Quotient.eq_zero_iff_mem.2 h] at this
  have h0 := (injective_iff_map_eq_zero π).1 hb.1 _ this
  have h1 := congrArg MvPowerSeries.constantCoeff h0
  rw [MvPowerSeries.constantCoeff_C, map_zero, Ideal.Quotient.eq_zero_iff_mem,
    show {r : O | 𝔠.modp ∧ ¬ IsUnit r} = ∅ from Set.ext fun r => by simp [m], Ideal.span_empty] at h1
  exact h1

theorem pairwise_exists_delta_sub_notMem_Ld (hV : 𝔠.Valid n) (f1 : F.F1) (v : WildPrime F) :
    Pairwise fun i k : Fin (n + 1) => ∃ g, (uL O F n).δ v g i - epow O g.1 1 * (uL O F n).δ v g k ∉ DiagonalPartIdeal O n 𝔠 := by
  intro i k ne
  by_cases c : rep 𝔠 v i = rep 𝔠 v k
  · have := isPrime_Ld (O := O) hV f1
    obtain ⟨B⟩ := nonempty_locBasis f1 v.2
    have t : v ∈ 𝔠.tie := by
      by_contra t; exact ne (by simpa [rep, t] using c)
    have m := (hV.tie v t).2.1
    refine ⟨B.g 0, fun h => ?_⟩
    have eq {y} (h : 𝔠.diag.Eqn O (uL O F n) y) : y ∈ DiagonalPartIdeal O n 𝔠 := Ideal.mem_sup_right (Ideal.subset_span h)
    have tie (j : Fin (n + 1)) : (uL O F n).δ v (B.g 0) j - (uL O F n).δ v (B.g 0) (rep 𝔠 v j) ∈ DiagonalPartIdeal O n 𝔠 := by
      by_cases c : v ∈ 𝔠.tie ∧ n / 2 < j.1
      · obtain ⟨⟨q, hq⟩, -, -⟩ := hV.tie v c.1
        have := j.2
        let x : Fin (n / 2 + 1) := ⟨j.1 - (n / 2 + 1), by omega⟩
        have hj : (sh (n / 2 + 1) x : Fin (n + 1)) = j := Fin.ext (by
          simp only [sh, x, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
        have hr : (sh 0 x : Fin (n + 1)) = rep 𝔠 v j := Fin.ext (by
          simp only [sh, x, rep, if_pos c, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt] <;> omega)
        have h1 := eq (.tie (𝔠 := 𝔠.diag) v (B.g 0) x x c.1)
        rw [hj, hr] at h1
        have := sub_mem (sub_mem (eq (.chr (𝔠 := 𝔠.diag) v (B.g 0) (rep 𝔠 v j))) (eq (.chr (𝔠 := 𝔠.diag) v (B.g 0) j))) h1
        convert this using 1; ring
      · simp [rep, if_neg c]
    have d : (uL O F n).δ v (B.g 0) i - (uL O F n).δ v (B.g 0) k ∈ DiagonalPartIdeal O n 𝔠 := by
      have := sub_mem (tie i) (tie k); rw [c] at this; simpa using this
    have h1 : (uL O F n).δ v (B.g 0) k * algebraMap O _ (1 - padicIntHom p O ((F.ε (B.g 0).1 : ℤ_[p]ˣ) : ℤ_[p])) ∈ DiagonalPartIdeal O n 𝔠 := by
      have := sub_mem h d
      convert this using 1; simp [epow]; ring
    have u : (uL O F n).δ v (B.g 0) k ∉ DiagonalPartIdeal O n 𝔠 := fun hm => by
      have h2 : (uL O F n).δ v (B.g 0) k - 1 ∈ maximalIdeal _ := co_mem (.par (.δ v (B.g 0) k))
      have h3 := sub_mem (le_maximalIdeal this.ne_top hm) h2
      rw [sub_sub_cancel] at h3
      exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h3)
    have := scalar_mem hV f1 m ((this.mem_or_mem h1).resolve_left u)
    rw [sub_eq_zero] at this
    exact eps_ne B (Units.ext (padicIntHom_injective (by rw [← this]; simp)))
  · exact avoids_ne hV f1 v c

end ArtinAllFieldsProofs.DecompositionCharFormalGroup
