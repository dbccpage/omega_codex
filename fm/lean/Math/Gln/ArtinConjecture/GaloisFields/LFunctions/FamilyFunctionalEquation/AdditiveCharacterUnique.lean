import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.EpsilonIndependence
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section approx
variable {k : Type} [Field k] [NumberField k]

theorem exists_integer_near_one_near_zero (v0 : RamanujanSelberg.Pl k) (T' : Finset (RamanujanSelberg.Pl k)) (hv0 : v0 ∉ T') {ε : ℝ} (hε : 0 < ε) :
    ∃ c : 𝓞 k, ‖FinitePlace.embedding v0 (algebraMap (𝓞 k) k c - 1)‖ ≤ ε ∧
      ∀ v ∈ T', ‖FinitePlace.embedding v (algebraMap (𝓞 k) k c)‖ ≤ ε := by
  have hnot : ¬ (∏ v ∈ T', v.asIdeal) ≤ v0.asIdeal := by
    intro h
    obtain ⟨w, hw, hle⟩ := (Ideal.IsPrime.prod_le v0.isPrime).1 h
    have : w = v0 := HeightOneSpectrum.ext (w.isMaximal.eq_of_le v0.isPrime.ne_top hle)
    exact hv0 (this ▸ hw)
  obtain ⟨b, hb, hbv⟩ := SetLike.not_le_iff_exists.1 hnot
  have hbT : ∀ v ∈ T', b ∈ v.asIdeal := fun v hv => (Ideal.prod_le_inf.trans (Finset.inf_le hv)) hb
  have hlt : ∀ v ∈ T', ‖FinitePlace.embedding v (algebraMap (𝓞 k) k b)‖ < 1 :=
    fun v hv => (FinitePlace.norm_lt_one_iff_mem (K := k) v b).2 (hbT v hv)
  have hpow : ∀ v ∈ T', ∃ n : ℕ, ‖FinitePlace.embedding v (algebraMap (𝓞 k) k b)‖ ^ n < ε :=
    fun v hv => exists_pow_lt_of_lt_one hε (hlt v hv)
  choose! nv hnv using hpow
  set K := T'.sup nv
  have hK : ∀ v ∈ T', ‖FinitePlace.embedding v (algebraMap (𝓞 k) k b)‖ ^ K ≤ ε := by
    intro v hv
    refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) (hlt v hv).le (Finset.le_sup hv)) (hnv v hv).le
  have hbk : b ^ K ∉ v0.asIdeal := fun h => hbv (v0.isPrime.mem_of_pow_mem _ h)
  obtain ⟨a, j, hj, haj⟩ := v0.isMaximal.exists_inv hbk
  set e := a * b ^ K
  have hu : 1 - e ∈ v0.asIdeal := by
    have : 1 - e = j := by rw [← haj]; ring
    rw [this]; exact hj
  have hul : ‖FinitePlace.embedding v0 (algebraMap (𝓞 k) k (1 - e))‖ < 1 :=
    (FinitePlace.norm_lt_one_iff_mem (K := k) v0 _).2 hu
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hul
  refine ⟨1 - (1 - e) ^ M, ?_, fun v hv => ?_⟩
  · have : algebraMap (𝓞 k) k (1 - (1 - e) ^ M) - 1 = -(algebraMap (𝓞 k) k (1 - e)) ^ M := by
      simp [map_sub, map_pow]
    rw [this, map_neg, norm_neg, map_pow, norm_pow]
    exact hM.le
  · have key : ∀ x : 𝓞 k, (1 : 𝓞 k) - (1 - x) ^ M = x * ∑ i ∈ Finset.range M, (1 - x) ^ i := fun x => by
      have := geom_sum_mul (1 - x) M
      linear_combination this
    rw [key e, map_mul, map_mul, norm_mul]
    have h1 : ‖FinitePlace.embedding v (algebraMap (𝓞 k) k (∑ i ∈ Finset.range M, (1 - e) ^ i))‖ ≤ 1 :=
      FinitePlace.norm_le_one (K := k) v _
    have h2 : ‖FinitePlace.embedding v (algebraMap (𝓞 k) k e)‖ ≤ ε := by
      simp only [e, map_mul, map_pow, norm_mul, norm_pow]
      have ha : ‖FinitePlace.embedding v (algebraMap (𝓞 k) k a)‖ ≤ 1 := FinitePlace.norm_le_one (K := k) v a
      calc _ ≤ 1 * ‖FinitePlace.embedding v (algebraMap (𝓞 k) k b)‖ ^ K :=
            mul_le_mul_of_nonneg_right ha (pow_nonneg (norm_nonneg _) _)
        _ ≤ ε := by rw [one_mul]; exact hK v hv
    calc _ ≤ ε * 1 := mul_le_mul h2 h1 (norm_nonneg _) hε.le
      _ = ε := mul_one ε
end approx

theorem prod_sub_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) :
    (∀ i ∈ s, ‖a i‖ ≤ 1) → (∀ i ∈ s, ‖b i‖ ≤ 1) → ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert i s hi ih =>
    intro ha hb
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have ih' := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hbi := hb i (Finset.mem_insert_self i s)
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    calc _ ≤ ‖(a i - b i) * ∏ j ∈ s, a j‖ + ‖b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j)‖ := norm_add_le _ _
      _ = ‖a i - b i‖ * ‖∏ j ∈ s, a j‖ + ‖b i‖ * ‖∏ j ∈ s, a j - ∏ j ∈ s, b j‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a i - b i‖ * 1 + 1 * ∑ j ∈ s, ‖a j - b j‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) (mul_le_mul hbi ih' (norm_nonneg _) zero_le_one)
      _ = _ := by ring

theorem standardAdditiveCharacter_unique : ArtinGaloisProofs.TensorFunctionalEquation.StandardAdditiveCharacterUnique := by
  intro k _ _ D D' hD hD' v0
  by_contra hne
  obtain ⟨y0, hy0⟩ : ∃ y0 : (LocalCorrespondence.lf v0).K, (D v0).ψ y0 ≠ (D' v0).ψ y0 := by
    by_contra h; push Not at h; exact hne (DFunLike.ext _ _ h)
  let ψ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).K → ℂ := fun v y => (((D v).ψ y : Circle) : ℂ)
  let ψ' : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).K → ℂ := fun v y => (((D' v).ψ y : Circle) : ℂ)
  have hn : ∀ v y, ‖ψ v y‖ = 1 := fun v y => Circle.norm_coe _
  have hn' : ∀ v y, ‖ψ' v y‖ = 1 := fun v y => Circle.norm_coe _
  have h0 : ∀ v, ψ v 0 = 1 := fun v => by simp [ψ]
  have h0' : ∀ v, ψ' v 0 = 1 := fun v => by simp [ψ']
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := by fun_prop
  have hc : ∀ v, Continuous (ψ v) := fun v => hcoe.comp (D v).cont
  have hc' : ∀ v, Continuous (ψ' v) := fun v => hcoe.comp (D' v).cont
  have hΔ : 0 < ‖ψ v0 y0 - ψ' v0 y0‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hy0 (Circle.coe_inj.1 h))
  have hbad := Filter.eventually_cofinite.1 (hD.1.and hD'.1)
  set T : Finset (RamanujanSelberg.Pl k) := insert v0 hbad.toFinset with hT
  have hv0T : v0 ∈ T := Finset.mem_insert_self _ _
  have hgood : ∀ v ∉ T, ∀ y : (LocalCorrespondence.lf v).K, ‖y‖ ≤ 1 → ψ v y = 1 ∧ ψ' v y = 1 := by
    intro v hv y hy
    have hvb : v ∉ hbad.toFinset := fun h => hv (Finset.mem_insert_of_mem h)
    rw [Set.Finite.mem_toFinset] at hvb
    simp only [Set.mem_setOf_eq, not_not] at hvb
    exact ⟨by simp [ψ, hvb.1 y hy], by simp [ψ', hvb.2 y hy]⟩
  set η : ℝ := ‖ψ v0 y0 - ψ' v0 y0‖ / (2 * ((T.card : ℝ) + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨ρ0, hρ0, hρ0v⟩ : ∃ ρ > 0, ∀ z : (LocalCorrespondence.lf v0).K, dist z y0 < ρ →
      ‖ψ v0 z - ψ v0 y0‖ < η ∧ ‖ψ' v0 z - ψ' v0 y0‖ < η := by
    obtain ⟨ρ1, h1, h1v⟩ := Metric.continuous_iff.1 (hc v0) y0 η hη
    obtain ⟨ρ2, h2, h2v⟩ := Metric.continuous_iff.1 (hc' v0) y0 η hη
    refine ⟨min ρ1 ρ2, lt_min h1 h2, fun z hz => ⟨?_, ?_⟩⟩
    · rw [← dist_eq_norm]; exact h1v z (hz.trans_le (min_le_left _ _))
    · rw [← dist_eq_norm]; exact h2v z (hz.trans_le (min_le_right _ _))
  have hrv : ∀ v : RamanujanSelberg.Pl k, ∃ ρ > 0, ∀ z : (LocalCorrespondence.lf v).K, ‖z‖ < ρ → ‖ψ v z - 1‖ < η ∧ ‖ψ' v z - 1‖ < η := by
    intro v
    obtain ⟨ρ1, h1, h1v⟩ := Metric.continuous_iff.1 (hc v) 0 η hη
    obtain ⟨ρ2, h2, h2v⟩ := Metric.continuous_iff.1 (hc' v) 0 η hη
    refine ⟨min ρ1 ρ2, lt_min h1 h2, fun z hz => ⟨?_, ?_⟩⟩
    · have := h1v z (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))
      rwa [dist_eq_norm, h0] at this
    · have := h2v z (by rw [dist_zero_right]; exact hz.trans_le (min_le_right _ _))
      rwa [dist_eq_norm, h0'] at this
  choose ρ hρ hρv using hrv
  set m : ℝ := min ρ0 (T.inf' ⟨v0, hv0T⟩ ρ) with hm
  have hm0 : 0 < m := lt_min hρ0 ((Finset.lt_inf'_iff _).2 fun v _ => hρ v)
  have hmv : ∀ v ∈ T, m ≤ ρ v := fun v hv => (min_le_right _ _).trans (Finset.inf'_le _ hv)
  have hm0' : m ≤ ρ0 := min_le_left _ _
  obtain ⟨r, hr⟩ : ∃ r : k, dist (algebraMap k (LocalCorrespondence.lf v0).K r) y0 < m / 2 := by
    obtain ⟨r, hr⟩ := (HeightOneSpectrum.denseRange_algebraMap k v0).exists_dist_lt y0 (half_pos hm0)
    exact ⟨r, by rw [dist_comm]; exact hr⟩
  obtain ⟨a, d, hd, hrad⟩ := IsFractionRing.div_surjective (A := 𝓞 k) r
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hBfin : {v : RamanujanSelberg.Pl k | v.asIdeal ∣ Ideal.span {d}}.Finite :=
    Ideal.finite_factors (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hd0)
  set B := hBfin.toFinset
  set R : ℝ := 1 + ∑ v ∈ T ∪ B, ‖FinitePlace.embedding v r‖ with hRdef
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ v ∈ T ∪ B, ‖FinitePlace.embedding v r‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hRv : ∀ v ∈ T ∪ B, ‖FinitePlace.embedding v r‖ ≤ R := by
    intro v hv
    have := Finset.single_le_sum (f := fun v => ‖FinitePlace.embedding v r‖) (fun _ _ => norm_nonneg _) hv
    linarith
  set ε : ℝ := min (m / 2) 1 / R with hεdef
  have hR0 : 0 < R := by linarith
  have hε : 0 < ε := div_pos (lt_min (half_pos hm0) one_pos) hR0
  have hεR : ε * R = min (m / 2) 1 := by rw [hεdef]; field_simp
  obtain ⟨c, hc1, hcT⟩ := exists_integer_near_one_near_zero v0 ((T ∪ B).erase v0) (Finset.notMem_erase v0 _) hε
  set ζ : k := algebraMap (𝓞 k) k c * r with hζ
  have hcle : ∀ v : RamanujanSelberg.Pl k, ‖FinitePlace.embedding v (algebraMap (𝓞 k) k c)‖ ≤ 1 :=
    fun v => FinitePlace.norm_le_one (K := k) v c
  have hsmall : ∀ v ∈ T ∪ B, v ≠ v0 → ‖FinitePlace.embedding v ζ‖ ≤ min (m / 2) 1 := by
    intro v hv hne
    rw [hζ, map_mul, norm_mul, ← hεR]
    exact mul_le_mul (hcT v (Finset.mem_erase.2 ⟨hne, hv⟩)) (hRv v hv) (norm_nonneg _) hε.le
  have hF1 : ∀ v ∉ T, ‖FinitePlace.embedding v ζ‖ ≤ 1 := by
    intro v hv
    have hne : v ≠ v0 := fun h => hv (h ▸ hv0T)
    by_cases hvB : v ∈ B
    · exact (hsmall v (Finset.mem_union_right _ hvB) hne).trans (min_le_right _ _)
    · have hdv : d ∉ v.asIdeal := by
        intro h; apply hvB
        rw [Set.Finite.mem_toFinset]
        exact Ideal.dvd_span_singleton.2 h
      have hd1 : ‖FinitePlace.embedding v (algebraMap (𝓞 k) k d)‖ = 1 :=
        (FinitePlace.norm_eq_one_iff_notMem (K := k) v d).2 hdv
      have hr1 : ‖FinitePlace.embedding v r‖ ≤ 1 := by
        rw [← hrad, map_div₀, norm_div, hd1, div_one]
        exact FinitePlace.norm_le_one (K := k) v a
      rw [hζ, map_mul, norm_mul]
      calc _ ≤ 1 * 1 := mul_le_mul (hcle v) hr1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hF2 : dist (algebraMap k (LocalCorrespondence.lf v0).K ζ) y0 < ρ0 := by
    have h1 : ‖FinitePlace.embedding v0 ζ - FinitePlace.embedding v0 r‖ ≤ m / 2 := by
      rw [← map_sub, hζ, show algebraMap (𝓞 k) k c * r - r = (algebraMap (𝓞 k) k c - 1) * r by ring, map_mul,
        norm_mul]
      calc _ ≤ ε * R := mul_le_mul hc1 (hRv v0 (Finset.mem_union_left _ hv0T)) (norm_nonneg _) hε.le
        _ ≤ m / 2 := by rw [hεR]; exact min_le_left _ _
    calc dist (algebraMap k (LocalCorrespondence.lf v0).K ζ) y0
        ≤ dist (algebraMap k (LocalCorrespondence.lf v0).K ζ) (algebraMap k (LocalCorrespondence.lf v0).K r) + dist (algebraMap k (LocalCorrespondence.lf v0).K r) y0 :=
          dist_triangle _ _ _
      _ < m / 2 + m / 2 := by
          rw [dist_eq_norm]
          exact add_lt_add_of_le_of_lt h1 hr
      _ = m := by ring
      _ ≤ ρ0 := hm0'
  have hF3 : ∀ v ∈ T, v ≠ v0 → ‖algebraMap k (LocalCorrespondence.lf v).K ζ‖ < ρ v := by
    intro v hv hne
    have := hsmall v (Finset.mem_union_left _ hv) hne
    calc ‖algebraMap k (LocalCorrespondence.lf v).K ζ‖ ≤ min (m / 2) 1 := this
      _ ≤ m / 2 := min_le_left _ _
      _ < m := half_lt_self hm0
      _ ≤ ρ v := hmv v hv
  have hglob : ∏ v ∈ T, ψ v (algebraMap k _ ζ) = ∏ v ∈ T, ψ' v (algebraMap k _ ζ) := by
    have e1 := hD.2 ζ
    have e2 := hD'.2 ζ
    have s1 : ∏ᶠ v, ψ v (algebraMap k (LocalCorrespondence.lf v).K ζ) = ∏ v ∈ T, ψ v (algebraMap k _ ζ) := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv; by_contra hvT; exact hv (hgood v hvT _ (hF1 v hvT)).1
    have s2 : ∏ᶠ v, ψ' v (algebraMap k (LocalCorrespondence.lf v).K ζ) = ∏ v ∈ T, ψ' v (algebraMap k _ ζ) := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv; by_contra hvT; exact hv (hgood v hvT _ (hF1 v hvT)).2
    rw [← s1, ← s2]
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (e1.trans e2.symm)
  let A : RamanujanSelberg.Pl k → ℂ := fun v => if v = v0 then ψ v0 y0 else 1
  let A' : RamanujanSelberg.Pl k → ℂ := fun v => if v = v0 then ψ' v0 y0 else 1
  have hA : ∏ v ∈ T, A v = ψ v0 y0 := by simp [A, Finset.prod_ite_eq', hv0T]
  have hA' : ∏ v ∈ T, A' v = ψ' v0 y0 := by simp [A', Finset.prod_ite_eq', hv0T]
  have hterm : ∀ v ∈ T, ‖ψ v (algebraMap k _ ζ) - A v‖ < η ∧ ‖ψ' v (algebraMap k _ ζ) - A' v‖ < η := by
    intro v hv
    by_cases hvv : v = v0
    · subst hvv
      simp only [A, A', if_true]
      exact hρ0v _ hF2
    · simp only [A, A', if_neg hvv]
      exact hρv v _ (hF3 v hv hvv)
  have hAn : ∀ v ∈ T, ‖A v‖ ≤ 1 := fun v _ => by
    by_cases hvv : v = v0 <;> simp [A, hvv, hn]
  have hAn' : ∀ v ∈ T, ‖A' v‖ ≤ 1 := fun v _ => by
    by_cases hvv : v = v0 <;> simp [A', hvv, hn']
  have hTne : T.Nonempty := ⟨v0, hv0T⟩
  have b1 : ‖∏ v ∈ T, ψ v (algebraMap k _ ζ) - ψ v0 y0‖ < T.card * η := by
    rw [← hA]
    calc _ ≤ ∑ v ∈ T, ‖ψ v (algebraMap k _ ζ) - A v‖ :=
          prod_sub_le T _ _ (fun v _ => (hn v _).le) hAn
      _ < ∑ v ∈ T, η := Finset.sum_lt_sum_of_nonempty hTne fun v hv => (hterm v hv).1
      _ = T.card * η := by simp
  have b2 : ‖∏ v ∈ T, ψ' v (algebraMap k _ ζ) - ψ' v0 y0‖ < T.card * η := by
    rw [← hA']
    calc _ ≤ ∑ v ∈ T, ‖ψ' v (algebraMap k _ ζ) - A' v‖ :=
          prod_sub_le T _ _ (fun v _ => (hn' v _).le) hAn'
      _ < ∑ v ∈ T, η := Finset.sum_lt_sum_of_nonempty hTne fun v hv => (hterm v hv).2
      _ = T.card * η := by simp
  have htri : ‖ψ v0 y0 - ψ' v0 y0‖ < 2 * (T.card * η) := by
    have e : ψ v0 y0 - ψ' v0 y0 = -(∏ v ∈ T, ψ v (algebraMap k _ ζ) - ψ v0 y0) +
        (∏ v ∈ T, ψ' v (algebraMap k _ ζ) - ψ' v0 y0) := by rw [hglob]; ring
    rw [e]
    calc _ ≤ ‖-(∏ v ∈ T, ψ v (algebraMap k _ ζ) - ψ v0 y0)‖ + ‖∏ v ∈ T, ψ' v (algebraMap k _ ζ) - ψ' v0 y0‖ :=
          norm_add_le _ _
      _ < T.card * η + T.card * η := by rw [norm_neg]; exact add_lt_add b1 b2
      _ = 2 * (T.card * η) := by ring
  have hfin : 2 * (T.card * η) ≤ ‖ψ v0 y0 - ψ' v0 y0‖ := by
    rw [hηdef]
    have hc0 : (0 : ℝ) < 2 * ((T.card : ℝ) + 1) := by positivity
    rw [show 2 * ((T.card : ℝ) * (‖ψ v0 y0 - ψ' v0 y0‖ / (2 * ((T.card : ℝ) + 1)))) =
      ‖ψ v0 y0 - ψ' v0 y0‖ * ((T.card : ℝ) / ((T.card : ℝ) + 1)) by field_simp]
    have : (T.card : ℝ) / ((T.card : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith [hΔ.le]
  linarith

end ArtinGaloisProofs.TensorFunctionalEquation
