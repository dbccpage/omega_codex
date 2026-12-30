import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.CharacterCount

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderCharacterFamily
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → PrimeOrderCharacters.St_dir → PrimeOrderCharacters.St_modp → PrimeOrderCharacters.PrimeOrderCharacterFamily₂ := by
  intro hq1 hq3 hdir hmod Θ hok k _ _ hChr p hp
  obtain ⟨C0, A, hC0⟩ := hmod p hp
  set d : ℕ := Module.finrank ℚ k with hd_def
  refine ⟨1 + d + d * |C0|, A, fun n => ?_⟩
  obtain ⟨m, G, hm, hlog, hcard, hcube⟩ := hC0 n
  haveI : NeZero m := ⟨hm.ne'⟩
  have hm0 : (m : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  obtain ⟨T, hT, hTprod⟩ := hq3 k (m : 𝓞 k) hm0
  obtain ⟨U, hUidx, hU⟩ := hdir Θ hok k hChr m T (fun v hv => (hT v).mpr hv)
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (DirichletCharacter ℂ m) := Fintype.ofFinite _
  let E : DirichletCharacter ℂ m → Pl k → ℂ := fun χ v => χ (Ideal.absNorm v.asIdeal)
  have hunit : ∀ v ∉ T, IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) :=
    fun v hv => unit_norm m v (fun h => hv ((hT v).mpr h))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨T, (Finset.univ : Finset G).val.map fun χ => E χ.1, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_eq_nat_card, hcard]
  · have hqpos : ∀ v, 0 < q v := fun v => by linarith [(hq1 k).1 v]
    have hlogT : ∑ v ∈ T, Real.log (q v) ≤ d * Real.log m := by
      rw [← Real.log_prod (fun v _ => (hqpos v).ne')]
      have h1 : (∏ v ∈ T, q v) ≤ (m : ℝ) ^ d := by
        calc _ ≤ (Ideal.absNorm (Ideal.span {(m : 𝓞 k)}) : ℝ) := hTprod
          _ = (m : ℝ) ^ d := by
            rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]; push_cast; rfl
      have hpos : 0 < ∏ v ∈ T, q v := Finset.prod_pos fun v _ => hqpos v
      calc Real.log (∏ v ∈ T, q v) ≤ Real.log ((m : ℝ) ^ d) := Real.log_le_log hpos h1
        _ = d * Real.log m := by rw [Real.log_pow]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hn6 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ A := one_le_pow₀ (by linarith)
    have hlog' : Real.log m ≤ |C0| * ((n : ℝ) + 1) ^ A :=
      hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self C0) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hlog' hd
    have h3 : 0 ≤ (d : ℝ) * ((n : ℝ) + 1) ^ A := by positivity
    unfold lg
    nlinarith
  · intro e he
    obtain ⟨χ, -, rfl⟩ := Multiset.mem_map.mp he
    refine ⟨(hU χ.1).1, fun v hv => ?_, ?_⟩
    · show χ.1 _ ^ p = 1
      rw [← MulChar.pow_apply' χ.1 hp.ne_zero, hcube χ.1 χ.2, MulChar.one_apply (hunit v hv)]
    · rw [Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
      have hle : (Finset.univ.filter fun ψ : G => ∀ᶠ v in cofinite, E ψ.1 v = E χ.1 v).card ≤
          (Finset.univ.filter fun ψ : DirichletCharacter ℂ m => ∀ x ∈ U, ψ x = 1).card := by
        refine Finset.card_le_card_of_injOn (fun ψ : G => ψ.1 * χ.1⁻¹) ?_ ?_
        · intro ψ hψ
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ ⊢
          refine (hU (ψ.1 * χ.1⁻¹)).2 ?_
          filter_upwards [hψ, T.eventually_cofinite_notMem] with v h1 h2
          simp only [E] at h1
          rw [MulChar.coeToFun_mul, Pi.mul_apply, h1, MulChar.inv_apply, ← map_mul,
            Ring.mul_inverse_cancel _ (hunit v h2), map_one]
        · intro ψ1 _ ψ2 _ h
          exact Subtype.ext (mul_right_cancel h)
      have hcnt : (Finset.univ.filter fun ψ : DirichletCharacter ℂ m => ∀ x ∈ U, ψ x = 1).card = U.index := by
        rw [← count_le m U, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have : ((Finset.univ.filter fun ψ : G => ∀ᶠ v in cofinite, E ψ.1 v = E χ.1 v).card : ℝ) ≤ d := by
        exact_mod_cast (hle.trans (hcnt ▸ le_refl _)).trans hUidx
      have h4 : (0 : ℝ) ≤ d * |C0| := mul_nonneg hd (abs_nonneg _)
      refine le_trans (le_of_eq ?_) (by linarith : ((Finset.univ.filter fun ψ : G => ∀ᶠ v in cofinite, E ψ.1 v = E χ.1 v).card : ℝ) ≤ 1 + d + d * |C0|)
      rfl
  · intro v hv j
    unfold NumberFieldPlaces.avg
    rw [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ]
    let f : G →* ℂ :=
      { toFun := fun ψ => ψ.1 ((Ideal.absNorm v.asIdeal : ℕ) : ZMod m) ^ j
        map_one' := by simp [MulChar.one_apply (hunit v hv)]
        map_mul' := fun a b => by
          simp only [Subgroup.coe_mul, MulChar.coeToFun_mul, Pi.mul_apply, mul_pow] }
    have hs : ((Finset.univ : Finset G).val.map ((fun e : Pl k → ℂ => e v ^ j) ∘ fun χ => E χ.1)).sum =
        ∑ ψ, f ψ := rfl
    rw [hs, sum_hom_units f]
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    split_ifs
    · right; exact div_self hc
    · left; simp

end GeneralLinearForms.Proofs₂.PrimeOrderCharacterFamily
