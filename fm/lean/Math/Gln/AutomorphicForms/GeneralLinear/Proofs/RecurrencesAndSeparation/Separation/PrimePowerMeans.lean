import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.PrimePowerSums.Statement

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationPrimePowerMeans
open GeneralLinearForms.SatakeSystemBackground

theorem cnt (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) (u : Finset (Pl F))
    (hu : ∀ v ∈ u, (p : 𝓞 F) ∈ v.asIdeal) : u.card ≤ Module.finrank ℚ F := by
  have h0 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simp [Ideal.span_singleton_eq_bot, hp.ne_zero]
  have hP : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)).isMaximal h0
  refine le_trans ?_ (Ideal.card_primesOverFinset_le_finrank (R := ℤ) (S := 𝓞 F) (K := ℚ) (L := F) h0)
  refine Finset.card_le_card_of_injOn (fun v => v.asIdeal) ?_ (fun a _ b _ h => HeightOneSpectrum.ext h)
  intro v hv
  rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff h0]
  refine ⟨v.isPrime, ⟨?_⟩⟩
  refine hP.eq_of_le (Ideal.comap_ne_top _ v.isPrime.ne_top) ?_
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show algebraMap ℤ (𝓞 F) (p : ℤ) ∈ v.asIdeal
  simpa using hu v hv

theorem lg (x : ℝ) (hx : 1 ≤ x) : Real.log x * (x ^ 2)⁻¹ ≤ 2 * x ^ (-(3 / 2) : ℝ) := by
  have h0 : 0 < x := by linarith
  have h1 := Real.log_le_rpow_div h0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 : x ^ (-(3 / 2) : ℝ) = x ^ ((1 / 2) : ℝ) * (x ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]; norm_num
  rw [h2]
  have h3 : 0 ≤ (x ^ 2)⁻¹ := by positivity
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3
    _ = _ := by ring

theorem sm (F : Type) [Field F] [NumberField F] (pv : Pl F → ℕ) (h1 : ∀ v, (pv v).Prime)
    (h2 : ∀ v, (pv v : 𝓞 F) ∈ v.asIdeal) (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (h : Pl F → ℝ) (h0 : ∀ v, 0 ≤ h v) (hle : ∀ v, h v ≤ b (pv v)) : Summable h := by
  refine summable_of_sum_le (c := Module.finrank ℚ F * ∑' n, b n) h0 fun u => ?_
  calc ∑ v ∈ u, h v ≤ ∑ v ∈ u, b (pv v) := Finset.sum_le_sum fun v _ => hle v
    _ = ∑ p ∈ u.image pv, (u.filter fun a => pv a = p).card • b p := Finset.sum_comp b pv
    _ ≤ ∑ p ∈ u.image pv, (Module.finrank ℚ F : ℝ) * b p := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hb0 p)
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hp
        exact_mod_cast cnt F (pv w) (h1 w) _ fun v hv => by
          rw [← (Finset.mem_filter.1 hv).2]; exact h2 v
    _ = Module.finrank ℚ F * ∑ p ∈ u.image pv, b p := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ fun i _ => hb0 i) (Nat.cast_nonneg _)

theorem main : GeneralLinearForms.SatakeSystems.SatakeSystemAnalyticProperties → GeneralLinearForms.PrimePowerSums.LogNormSeriesDiverges → GeneralLinearForms.PrimePowerMeans.PlaceNormIsPrimePower → GeneralLinearForms.RecurrencesAndSeparation.InfinitelyManyPrimeNormPlaces := by
  intro hok hdv hpf F _ _
  by_contra hfin
  rw [Set.not_infinite] at hfin
  refine hdv _ hok.1 F ?_
  choose pv fv a1 a2 a3 a4 a5 using hpf F
  rw [← hfin.summable_compl_iff, summable_subtype_iff_indicator]
  set n := Module.finrank ℚ F
  have hb : Summable fun m : ℕ => (n : ℝ) * (2 * (m : ℝ) ^ (-(3 / 2) : ℝ)) :=
    ((Real.summable_nat_rpow.2 (by norm_num)).mul_left 2).mul_left _
  have hq1 : ∀ v : Pl F, (1 : ℝ) ≤ q v := fun v => by
    have : 1 ≤ Ideal.absNorm v.asIdeal := by rw [a4 v]; exact Nat.one_le_pow _ _ (a1 v).pos
    simp only [q]; exact_mod_cast this
  refine sm F pv a1 a5 _ hb (fun m => by positivity) _ (fun v => ?_) fun v => ?_
  · refine Set.indicator_nonneg (fun v _ => ?_) v
    exact mul_nonneg (Real.log_nonneg (hq1 v)) (inv_nonneg.2 (by linarith [hq1 v]))
  · by_cases hv : v ∈ {v : Pl F | (Ideal.absNorm v.asIdeal).Prime}ᶜ
    · rw [Set.indicator_of_mem hv]
      have hf : 2 ≤ fv v := by
        rcases Nat.lt_or_ge (fv v) 2 with h | h
        · exfalso
          have : fv v = 1 := le_antisymm (by omega) (a2 v)
          apply hv
          show (Ideal.absNorm v.asIdeal).Prime
          rw [a4 v, this, pow_one]; exact a1 v
        · exact h
      have hp1 : (1 : ℝ) ≤ pv v := by exact_mod_cast (a1 v).pos
      have hq : q v = (pv v : ℝ) ^ fv v := by simp only [q, a4 v]; push_cast; rfl
      have hl0 := Real.log_nonneg hp1
      rw [hq, Real.log_pow]
      have e1 : ((pv v : ℝ) ^ fv v)⁻¹ ≤ ((pv v : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 hf)
      have e2 : (fv v : ℝ) ≤ n := by exact_mod_cast a3 v
      calc (fv v : ℝ) * Real.log (pv v) * ((pv v : ℝ) ^ fv v)⁻¹
          ≤ (n : ℝ) * Real.log (pv v) * ((pv v : ℝ) ^ 2)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right e2 hl0) e1 (by positivity) (by positivity)
        _ = (n : ℝ) * (Real.log (pv v) * ((pv v : ℝ) ^ 2)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (lg _ hp1) (Nat.cast_nonneg _)
    · rw [Set.indicator_of_notMem hv]; positivity

end GeneralLinearForms.Proofs₂.SeparationPrimePowerMeans
