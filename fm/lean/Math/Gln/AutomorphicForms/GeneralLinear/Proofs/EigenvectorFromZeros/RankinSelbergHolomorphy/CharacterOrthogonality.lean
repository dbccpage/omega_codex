import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.LocalCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.IwahoriForms
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ GeneralLinearForms.Proofs₂.WhittakerLevelInvariance

variable {k : Type} [Field k] [NumberField k] {J : ℕ} {u : Pl k}

theorem ch1 (hb : St_bas) (hp : St_psi) (hd : AdelicAnalysis.St_dif) (hs : St_sa) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {t : u.adicCompletion k} (ht : t ≠ 0) :
    ∃ (X : Finset (u.adicCompletion k)) (N : ℕ), N ≠ 0 ∧ ∀ r, ‖r‖ ≤ 1 → ∑ x ∈ X, pc u c (r * x) = if ‖r‖ ≤ ‖t‖ then (N : ℂ) else 0 := by
  have htp : 0 < ‖t‖ := norm_pos_iff.2 ht
  obtain ⟨I, hI, hI0⟩ := ideal_ex (u := u) hb htp
  have : Finite (𝓞 k ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ hI0
  have := Fintype.ofFinite (𝓞 k ⧸ I)
  set al := algebraMap (𝓞 k) (u.adicCompletion k) with hal
  have hout : ∀ a : 𝓞 k, ‖al (Ideal.Quotient.mk I a).out - al a‖ ≤ ‖t‖ := fun a => by
    rw [← map_sub, ← hI, ← Ideal.Quotient.eq]; exact Quotient.out_eq' _
  have hinj : Function.Injective fun a : 𝓞 k ⧸ I => al a.out / t := by
    intro a b e
    have e1 : al a.out = al b.out := by
      have := congrArg (· * t) e
      simpa [div_mul_cancel₀ _ ht] using this
    have e2 : a.out - b.out ∈ I := by rw [hI, map_sub, e1, sub_self, norm_zero]; exact htp.le
    rw [← Ideal.Quotient.eq] at e2
    have o1 : Ideal.Quotient.mk I a.out = a := Quotient.out_eq' _
    have o2 : Ideal.Quotient.mk I b.out = b := Quotient.out_eq' _
    rwa [o1, o2] at e2
  refine ⟨Finset.univ.image fun a : 𝓞 k ⧸ I => al a.out / t, Fintype.card (𝓞 k ⧸ I), Fintype.card_ne_zero, fun r hr => ?_⟩
  rw [Finset.sum_image fun a _ b _ e => hinj e]
  have close : ∀ x y : u.adicCompletion k, ‖x - y‖ ≤ ‖t‖ → pc u c (r * (x / t)) = pc u c (r * (y / t)) := by
    intro x y h
    have e : r * (x / t) = r * (y / t) + r * ((x - y) / t) := by field_simp; ring
    rw [e, localChar_add hb hp, localCharacter_eq_one_of_norm_le_one hb hd hU (x := r * ((x - y) / t)), mul_one]
    rw [norm_mul, norm_div]
    exact mul_le_one₀ hr (div_nonneg (norm_nonneg _) htp.le) ((div_le_one htp).2 h)
  split_ifs with h
  · rw [Finset.sum_congr rfl fun a _ => localCharacter_eq_one_of_norm_le_one hb hd hU (x := r * (al a.out / t)) (by
      rw [norm_mul, norm_div, mul_div_assoc', div_le_one htp]
      exact (mul_le_mul h (alg_le hb _) (norm_nonneg _) htp.le).trans (by rw [mul_one]))]
    simp
  · have h1 := mt (dif_iff hb hd hU (r / t)).1 (by rw [norm_div, div_le_one htp]; exact h)
    push Not at h1
    obtain ⟨x₀, hx₀, hne⟩ := h1
    obtain ⟨o, ho⟩ := exists_ringOfIntegers_norm_sub_lt hb hs x₀ hx₀ htp
    set b := Ideal.Quotient.mk I o with hbdef
    have hχb : pc u c (r * (al b.out / t)) ≠ 1 := by
      rw [close (al b.out) x₀ (by
        have : al b.out - x₀ = (al b.out - al o) - (x₀ - al o) := by ring
        rw [this]; exact norm_sub_le_of_le₄ hb (hout o) ho.le)]
      have e : r * (x₀ / t) = r / t * x₀ := by ring
      rw [e]; exact hne
    have hadd : ∀ a : 𝓞 k ⧸ I, pc u c (r * (al (a + b).out / t)) = pc u c (r * (al a.out / t)) * pc u c (r * (al b.out / t)) := by
      intro a
      rw [← localChar_add hb hp, ← mul_add, ← add_div]
      apply close
      rw [← map_add, ← map_sub, ← hI, ← Ideal.Quotient.eq, map_add]
      have o1 : Ideal.Quotient.mk I a.out = a := Quotient.out_eq' _
      have o2 : Ideal.Quotient.mk I b.out = b := Quotient.out_eq' _
      rw [o1, o2]; exact Quotient.out_eq' _
    have hsum : ∑ a : 𝓞 k ⧸ I, pc u c (r * (al a.out / t)) = (∑ a : 𝓞 k ⧸ I, pc u c (r * (al a.out / t))) * pc u c (r * (al b.out / t)) := by
      rw [Finset.sum_mul, ← Fintype.sum_equiv (Equiv.addRight b) _ _ fun a => rfl]
      exact Finset.sum_congr rfl fun a _ => hadd a
    by_contra h0
    exact hχb (mul_left_cancel₀ h0 (by rw [mul_one]; exact hsum.symm))

theorem exists_finite_character_sum_eq_ite (hb : St_bas) (hp : St_psi) (hd : AdelicAnalysis.St_dif) (hs : St_sa) {c : k} (hU : IsUnramifiedCharacterOff c {u}ᶜ) {t : u.adicCompletion k} (ht : t ≠ 0) (m : ℕ) :
    ∃ (X : Finset (Fin m → u.adicCompletion k)) (N : ℂ), N ≠ 0 ∧ ∀ r : Fin m → u.adicCompletion k, (∀ i, ‖r i‖ ≤ 1) →
      ∑ x ∈ X, pc u c (∑ i, r i * x i) = if ∀ i, ‖r i‖ ≤ ‖t‖ then N else 0 := by
  obtain ⟨X, N, hN, h⟩ := ch1 hb hp hd hs hU ht
  refine ⟨Fintype.piFinset fun _ => X, (N : ℂ) ^ m, pow_ne_zero _ (Nat.cast_ne_zero.2 hN), fun r hr => ?_⟩
  simp only [localChar_sum hb hp]
  rw [← Finset.prod_univ_sum (fun _ => X) (fun i x => pc u c (r i * x)), Finset.prod_congr rfl fun i _ => h (r i) (hr i), Finset.prod_ite_zero]
  simp

end GeneralLinearForms.Proofs₂.RankinSelbergLevelCutoff
