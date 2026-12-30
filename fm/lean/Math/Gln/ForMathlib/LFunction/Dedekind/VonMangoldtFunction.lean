import Gln.ForMathlib.LFunction.LogSeries
import Gln.ForMathlib.NumberField.Order
later_mathlib

open ArithmeticFunction Asymptotics IsDedekindDomain Module Complex

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]

theorem finite_setOf_absNorm_pow_eq (n : ℕ) :
    {x : HeightOneSpectrum (𝓞 F) × ℕ+ | Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n}.Finite := by
  have primes : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le n).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  refine (primes.prod ((Set.finite_Iic n).preimage PNat.coe_injective.injOn)).subset ?_
  rintro ⟨v, j⟩ rfl
  exact ⟨Nat.le_self_pow j.ne_zero _, (Nat.lt_pow_self (HeightOneSpectrum.one_lt_absNorm v)).le⟩

noncomputable def primePowersOfNorm (n : ℕ) : Finset (HeightOneSpectrum (𝓞 F) × ℕ+) :=
  (finite_setOf_absNorm_pow_eq F n).toFinset

variable {F}

@[simp] theorem mem_primePowersOfNorm {n : ℕ} {x : HeightOneSpectrum (𝓞 F) × ℕ+} :
    x ∈ primePowersOfNorm F n ↔ Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) = n :=
  Set.Finite.mem_toFinset _

theorem injOn_fst_primePowersOfNorm (n : ℕ) :
    Set.InjOn Prod.fst (primePowersOfNorm F n : Set (HeightOneSpectrum (𝓞 F) × ℕ+)) := by
  rintro ⟨v, j⟩ hj ⟨w, k⟩ hk (rfl : v = w)
  exact Prod.ext rfl <| PNat.eq <| Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) <|
    (mem_primePowersOfNorm.1 hj).trans (mem_primePowersOfNorm.1 hk).symm

theorem exists_residueChar_pow_eq (v : HeightOneSpectrum (𝓞 F)) {j : ℕ} (hj : 0 < j) :
    ∃ i > 0, v.residueChar ^ i = Ideal.absNorm v.asIdeal ^ j :=
  ⟨_, mul_pos (v.asIdeal.inertiaDeg_pos ℤ) hj, by rw [pow_mul, Ideal.pow_inertiaDeg]⟩

theorem finsum_logNorm_le {n : ℕ} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, ∃ i > 0, v.residueChar ^ i = n) : ∑ᶠ v ∈ S, v.logNorm ≤ finrank ℚ F * Λ n := by
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · simp [mul_nonneg]
  obtain ⟨i, hi, rfl⟩ := hS v hv
  have dvd (w) (hw : w ∈ S) : w.residueChar ∣ v.residueChar :=
    have ⟨k, hk, eq⟩ := hS w hw
    w.residueChar_prime.dvd_of_dvd_pow (eq ▸ dvd_pow_self _ hk.ne')
  rw [← div_le_iff₀' (mod_cast finrank_pos)]
  calc truncatedCount S ≤ Real.log v.residueChar :=
        truncatedCount_le_log_of_residueChar_dvd v.residueChar_prime.ne_zero dvd
    _ = Λ (v.residueChar ^ i) := by
      rw [vonMangoldt_apply_pow hi.ne', vonMangoldt_apply_prime v.residueChar_prime]

variable (F)

noncomputable def vonMangoldt (n : ℕ) : ℝ := ∑ x ∈ primePowersOfNorm F n, x.1.logNorm

theorem vonMangoldt_le (n : ℕ) : vonMangoldt F n ≤ finrank ℚ F * Λ n := by
  rw [vonMangoldt, ← finsum_mem_coe_finset, ← finsum_mem_image (injOn_fst_primePowersOfNorm n)]
  refine finsum_logNorm_le (Set.forall_mem_image.2 fun ⟨v, j⟩ hx => ?_)
  obtain rfl := mem_primePowersOfNorm.1 hx
  exact exists_residueChar_pow_eq v j.pos

variable {F} {t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ}

variable (t) in
noncomputable def weightedVonMangoldt (n : ℕ) : ℂ :=
  ∑ x ∈ primePowersOfNorm F n, t x.1 x.2 * x.1.logNorm

theorem weightedVonMangoldt_one (n : ℕ) :
    weightedVonMangoldt (F := F) (fun _ _ => 1) n = vonMangoldt F n := by
  simp [weightedVonMangoldt, vonMangoldt]

theorem isBigO_weightedVonMangoldt {C : ℝ} (ht : ∀ v j, ‖t v j‖ ≤ C) :
    weightedVonMangoldt t =O[⊤] ⇑Λ := by
  refine isBigO_top.2 ⟨|C| * finrank ℚ F, fun n => ?_⟩
  calc ‖weightedVonMangoldt t n‖ ≤ |C| * vonMangoldt F n := by
        rw [vonMangoldt, Finset.mul_sum]
        refine norm_sum_le_of_le _ fun x _ => ?_
        have := x.1.logNorm_pos.le
        grw [norm_mul, Complex.norm_of_nonneg this, ht, ← le_abs_self C]
    _ ≤ _ := by grw [vonMangoldt_le, ← Real.le_norm_self, mul_assoc]

variable (F) in
theorem isBigO_vonMangoldt : (fun n => (vonMangoldt F n : ℂ)) =O[⊤] ⇑Λ :=
  (isBigO_weightedVonMangoldt fun _ _ => le_rfl).congr_left weightedVonMangoldt_one

end NumberField
