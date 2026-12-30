import Gln.ForMathlib.NumberTheory.NumberField.Ideals

noncomputable section
namespace AlgebraicNumberTheory
open NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

def idealCount (K : Type) [Field K] [NumberField K] (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

theorem idealCount_eq_card_idealsOfNorm (n : ℕ) : idealCount K n = (idealsOfNorm K n).card :=
  Nat.card_eq_card_finite_toFinset _

theorem lSeriesSummable_idealCount (s : ℝ) (hs : 1 < s) : LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop (𝓝 l) := by
    refine ⟨_, ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_⟩
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, idealCount]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ l ?_
    · filter_upwards [eventually_ne_atTop 0] with n hn h
      simp [hn] at h
    · exact hl.congr fun n => by simp
  simpa using LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun n => Nat.cast_nonneg _) zero_le_one
    (s := (s : ℂ)) (by simpa using hs)

theorem finite_nonZeroDivisors_absNorm_eq (n : ℕ) : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} :=
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := (Ideal.finite_setOfPred_absNorm_eq n).to_subtype
  Finite.of_injective (fun I => (⟨I.1.1, I.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}))
    fun a b h => by
      have h' := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')

theorem card_nonZeroDivisors_absNorm_eq (n : ℕ) (hn : n ≠ 0) : Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n} = idealCount K n :=
  Nat.card_congr
    { toFun := fun I => ⟨I.1.1, I.2⟩
      invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_iff_ne_zero.2 fun h => hn (by rw [← I.2, h]; simp)⟩, I.2⟩
      left_inv := fun I => rfl
      right_inv := fun I => rfl }

theorem summable_and_tsum_absNorm_rpow_eq_dedekindZeta (s : ℝ) (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s)) ∧
      ((∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm I.1 : ℝ) ^ (-s) : ℝ) : ℂ) = dedekindZeta K s := by
  let e := Equiv.sigmaFiberEquiv fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm I.1
  let F := fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s)
  have hfin := finite_nonZeroDivisors_absNorm_eq (K := K)
  have exists_place_above₆ : ∀ n, (∑' x : {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n}, F x.1) =
      (LSeries.term (fun n => (idealCount K n : ℂ)) s n).re := fun n => by
    have := Fintype.ofFinite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm I.1 = n}
    rw [tsum_fintype, Finset.sum_congr rfl (g := fun _ => (n : ℝ) ^ (-s)) fun x _ => by simp [F, x.2],
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -s ≠ 0)]
    · rw [card_nonZeroDivisors_absNorm_eq n hn, LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow n.cast_nonneg, ← Complex.ofReal_div, Complex.ofReal_re,
        Real.rpow_neg n.cast_nonneg, div_eq_mul_inv]
  have h0 : ∀ I, 0 ≤ F I := fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS : Summable (F ∘ e) := by
    refine (summable_sigma_of_nonneg fun x => h0 _).2 ⟨fun n => Summable.of_finite, ?_⟩
    exact (Complex.reCLM.summable (lSeriesSummable_idealCount s hs)).congr fun n => by
      simp only [Complex.reCLM_apply]; exact (exists_place_above₆ n).symm
  refine ⟨e.summable_iff.1 hS, ?_⟩
  rw [← e.tsum_eq, show (∑' c, (Ideal.absNorm (e c).1 : ℝ) ^ (-s)) = ∑' c, (F ∘ e) c from rfl,
    hS.tsum_sigma' (fun n => Summable.of_finite), Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [show (∑' c, (F ∘ e) ⟨n, c⟩) = _ from exists_place_above₆ n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg, ← Complex.ofReal_div, Complex.ofReal_re]
    simp [idealCount]

end AlgebraicNumberTheory
