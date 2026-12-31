import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain Finset RamanujanSelberg Filter Asymptotics
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlaceNormsSecond
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.NumberFieldPlaces

theorem main : St_q2 := by
  intro k _ _ s hs
  have hinj : Function.Injective (fun v : Pl k => v.asIdeal) := fun v w h => HeightOneSpectrum.ext h
  have hfin : ∀ n : ℕ, {v : Pl k | Ideal.absNorm v.asIdeal = n}.Finite := fun n =>
    (Ideal.finite_setOfPred_absNorm_eq n).preimage hinj.injOn
  have hfinle : ∀ n : ℕ, {v : Pl k | Ideal.absNorm v.asIdeal ≤ n}.Finite := fun n =>
    (Ideal.finite_setOfPred_absNorm_le n).preimage hinj.injOn
  let c : ℕ → ℕ := fun n => {v : Pl k | Ideal.absNorm v.asIdeal = n}.ncard
  have hsum_le : ∀ n : ℕ, (∑ j ∈ Finset.Icc 1 n, (c j : ℝ))
      ≤ (Nat.card {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} : ℝ) := by
    intro n
    set Fn := (hfinle n).toFinset with hFn
    have h1 : ∀ j ∈ Finset.Icc 1 n, c j = (Fn.filter (fun v => Ideal.absNorm v.asIdeal = j)).card := by
      intro j hj
      show Set.ncard {v : Pl k | Ideal.absNorm v.asIdeal = j} = _
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, hFn, Set.Finite.mem_toFinset]
      constructor
      · intro h; exact ⟨by rw [h]; exact (Finset.mem_Icc.1 hj).2, h⟩
      · exact fun h => h.2
    have h2 : (∑ j ∈ Finset.Icc 1 n, c j) ≤ Fn.card := by
      rw [Finset.sum_congr rfl h1, Finset.card_eq_sum_card_fiberwise
        (f := fun v => Ideal.absNorm v.asIdeal) (t := Finset.range (n + 1))]
      · exact Finset.sum_le_sum_of_subset (fun j hj => by
          simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
      · intro v hv
        have hv' : v ∈ {v : Pl k | Ideal.absNorm v.asIdeal ≤ n} := (hfinle n).mem_toFinset.1 (hFn ▸ hv)
        exact Finset.mem_range.2 (Nat.lt_succ_of_le hv')
    have h3 : Fn.card ≤ Nat.card {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} := by
      have : Finite {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ (n : ℝ)} := by
        have := (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 k) n).to_subtype
        exact Finite.of_injective
          (fun I => (⟨I.1, by have := I.2; simp only [Set.mem_ofPred_eq]; exact_mod_cast this⟩ :
            {I : Ideal (𝓞 k) | Ideal.absNorm I ≤ n}))
          (fun a b h => Subtype.ext (congrArg Subtype.val h :))
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_le_card_of_injective (fun v => ⟨v.1.asIdeal, by
        have := v.2; simp only [hFn, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
        exact_mod_cast this⟩) ?_
      intro a b h
      exact Subtype.ext (hinj (congrArg Subtype.val h :))
    have := h2.trans h3
    exact_mod_cast this
  have hO : (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ‖((c j : ℕ) : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have ht := (NumberField.Ideal.tendsto_norm_le_div_atTop k).isBigO_one ℝ
    have h1 : (fun x : ℝ => (Nat.card {I : Ideal (𝓞 k) // (Ideal.absNorm I : ℝ) ≤ x} : ℝ))
        =O[atTop] fun x : ℝ => x := by
      have := ht.mul (isBigO_refl (fun x : ℝ => x) atTop)
      simp only [one_mul] at this
      refine this.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [eventually_ne_atTop 0] with x hx
      exact div_mul_cancel₀ _ hx
    have h2 := h1.comp_tendsto tendsto_natCast_atTop_atTop
    refine IsBigO.trans ?_ (h2.congr_right (fun n => by simp))
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp only [Complex.norm_natCast, Function.comp, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact hsum_le n
  have hL : LSeriesSummable (fun n => ((c n : ℕ) : ℂ)) (s : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO hO zero_le_one (by simpa using hs)
  have hg : Summable fun n : ℕ => (c n : ℝ) * (n : ℝ) ^ (-s) := by
    have hn := summable_norm_iff.2 hL
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn0.ne', norm_div, Complex.norm_natCast,
        Complex.norm_natCast_cpow_of_pos hn0, Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg _),
        div_eq_mul_inv]
  have hpart := summable_partition (f := fun v : Pl k => q v ^ (-s))
    (fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (s := fun n : ℕ => {v : Pl k | Ideal.absNorm v.asIdeal = n})
    (fun v => ⟨Ideal.absNorm v.asIdeal, rfl, fun j hj => hj.symm⟩)
  refine hpart.2 ⟨fun n => ?_, ?_⟩
  · have := (hfin n).to_subtype
    exact Summable.of_finite
  · refine hg.congr fun n => ?_
    symm
    let _ := (hfin n).fintype
    rw [tsum_fintype]
    have e : ∀ v : {v : Pl k | Ideal.absNorm v.asIdeal = n}, q v.1 ^ (-s) = (n : ℝ) ^ (-s) := by
      intro v
      have h := v.2
      simp only [Set.mem_ofPred_eq] at h
      simp only [q, h]
    rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end GeneralLinearForms.Proofs₂.PlaceNormsSecond
