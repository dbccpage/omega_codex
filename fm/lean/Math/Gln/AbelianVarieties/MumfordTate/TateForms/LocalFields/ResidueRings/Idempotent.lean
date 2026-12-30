import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs

open NumberField
noncomputable section
namespace MumfordTateTateForms.LU

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L] (io : L →+* ℂ_[p])

theorem norm_p_padicComplex_eq_inv₄ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at h
  rw [← h]
  first
  | simp
  | norm_cast
  | (congr 1; simp)

theorem embedding_integer_mul (a b : 𝓞 L) : io ((a * b : 𝓞 L) : L) = io a * io b :=
  map_mul (io.comp (algebraMap (𝓞 L) L)) a b
theorem embedding_integer_add (a b : 𝓞 L) : io ((a + b : 𝓞 L) : L) = io a + io b :=
  map_add (io.comp (algebraMap (𝓞 L) L)) a b
theorem embedding_integer_zero : io ((0 : 𝓞 L) : L) = 0 := map_zero (io.comp (algebraMap (𝓞 L) L))
theorem embedding_integer_one : io ((1 : 𝓞 L) : L) = 1 := map_one (io.comp (algebraMap (𝓞 L) L))
theorem embedding_integer_natCast (n : ℕ) : io ((n : 𝓞 L) : L) = (n : ℂ_[p]) :=
  map_natCast (io.comp (algebraMap (𝓞 L) L)) n
theorem embedding_integer_prod {α : Type} (S : Finset α) (f : α → 𝓞 L) :
    io ((∏ i ∈ S, f i : 𝓞 L) : L) = ∏ i ∈ S, io (f i) :=
  map_prod (io.comp (algebraMap (𝓞 L) L)) f S
theorem ringOfIntegers_coe_mul₂ (a b : 𝓞 L) : ((a * b : 𝓞 L) : L) = (a : L) * b := map_mul (algebraMap (𝓞 L) L) a b
theorem ringOfIntegers_coe_sub_one (j : 𝓞 L) : ((j - 1 : 𝓞 L) : L) = (j : L) - 1 :=
  (map_sub (algebraMap (𝓞 L) L) j 1).trans (by first | rfl | simp | (rw [map_one]) | (rw [map_one]; rfl))
theorem norm_embedding_integer_mul (a b : 𝓞 L) : ‖io ((a * b : 𝓞 L) : L)‖ = ‖io a‖ * ‖io b‖ := by
  rw [embedding_integer_mul, norm_mul]
theorem norm_embedding_integer_p_pow (r : ℕ) : ‖io (((p ^ r : ℕ) : 𝓞 L) : L)‖ = ((p : ℝ) ^ r)⁻¹ := by
  rw [embedding_integer_natCast, Nat.cast_pow, norm_pow, norm_p_padicComplex_eq_inv₄, inv_pow]

theorem norm_embedding_integer_le_one₃ (a : 𝓞 L) : ‖io a‖ ≤ 1 := by
  let v : Valuation ℂ_[p] NNReal := NormedField.valuation
  have h2 : IsIntegral v.integer (io a) :=
    (a.isIntegral_coe).map_of_comp_eq (Int.castRingHom v.integer) io (RingHom.ext_int _ _)
  have h3 := (Valuation.integer.integers v).mem_of_integral h2
  have h4 : ‖io a‖₊ ≤ 1 := h3
  exact_mod_cast h4

def padicNormPrime : Ideal (𝓞 L) where
  carrier := {a | ‖io a‖ < 1}
  add_mem' {a b} ha hb := by
    show ‖io ((a + b : 𝓞 L) : L)‖ < 1
    rw [embedding_integer_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show ‖io ((0 : 𝓞 L) : L)‖ < 1
    rw [embedding_integer_zero, norm_zero]; exact zero_lt_one
  smul_mem' c a ha := by
    show ‖io ((c * a : 𝓞 L) : L)‖ < 1
    rw [norm_embedding_integer_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_integer_le_one₃ io c)).trans_lt ha

theorem mem_padicNormPrime_iff (a : 𝓞 L) : a ∈ padicNormPrime io ↔ ‖io a‖ < 1 := Iff.rfl

theorem norm_eq_one_of_notMem_padicNormPrime {s : 𝓞 L} (hs : s ∉ padicNormPrime io) : ‖io s‖ = 1 := by
  rw [mem_padicNormPrime_iff] at hs
  exact le_antisymm (norm_embedding_integer_le_one₃ io s) (not_lt.mp hs)

theorem padicNormPrime_isPrime : (padicNormPrime io).IsPrime := by
  refine ⟨?_, ?_⟩
  · refine (Ideal.ne_top_iff_one _).mpr ?_
    rw [mem_padicNormPrime_iff, embedding_integer_one, norm_one]
    exact lt_irrefl 1
  · intro a b h
    rw [mem_padicNormPrime_iff, norm_embedding_integer_mul] at h
    rw [mem_padicNormPrime_iff, mem_padicNormPrime_iff]
    by_contra hc
    push_neg at hc
    nlinarith [hc.1, hc.2, norm_nonneg (io a), norm_nonneg (io b)]

theorem natCast_p_mem_padicNormPrime : ((p : ℕ) : 𝓞 L) ∈ padicNormPrime io := by
  rw [mem_padicNormPrime_iff, embedding_integer_natCast, norm_p_padicComplex_eq_inv₄]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  first
  | exact inv_lt_one_of_one_lt₀ h1
  | exact inv_lt_one h1
  | (rw [inv_lt_one_iff₀]; right; exact h1)

theorem padicNormPrime_ne_bot : padicNormPrime io ≠ ⊥ := by
  intro h
  have hp := natCast_p_mem_padicNormPrime io
  rw [h, Ideal.mem_bot] at hp
  have h2 := congrArg (fun z : 𝓞 L => ‖io z‖) hp
  simp only [embedding_integer_natCast, embedding_integer_zero, norm_p_padicComplex_eq_inv₄, norm_zero] at h2
  have h3 : (0 : ℝ) < (p : ℝ)⁻¹ := by
    have := (Fact.out : p.Prime).pos
    positivity
  linarith

theorem exists_notMem_padicNormPrime_mul_dvd_total (a a' : 𝓞 L) :
    ∃ s : 𝓞 L, s ∉ padicNormPrime io ∧ ∃ c : 𝓞 L, s * a = a' * c ∨ s * a' = a * c := by
  haveI := padicNormPrime_isPrime io
  haveI : IsDiscreteValuationRing (Localization.AtPrime (padicNormPrime io)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (A := 𝓞 L)
      (hP := padicNormPrime_ne_bot io) (Aₘ := Localization.AtPrime (padicNormPrime io))
  have hinj : Function.Injective (algebraMap (𝓞 L) (Localization.AtPrime (padicNormPrime io))) :=
    IsLocalization.injective (Localization.AtPrime (padicNormPrime io))
      (padicNormPrime io).primeCompl_le_nonZeroDivisors
  rcases ValuationRing.dvd_total (algebraMap (𝓞 L) (Localization.AtPrime (padicNormPrime io)) a)
      (algebraMap (𝓞 L) (Localization.AtPrime (padicNormPrime io)) a') with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨⟨c0, s⟩, hs⟩ := IsLocalization.surj (padicNormPrime io).primeCompl z
    refine ⟨(s : 𝓞 L), s.2, c0, Or.inr ?_⟩
    apply hinj
    simp only [map_mul]
    rw [hz, ← hs]
    ring
  · obtain ⟨⟨c0, s⟩, hs⟩ := IsLocalization.surj (padicNormPrime io).primeCompl z
    refine ⟨(s : 𝓞 L), s.2, c0, Or.inl ?_⟩
    apply hinj
    simp only [map_mul]
    rw [hz, ← hs]
    ring

theorem exists_unit_mul_eq_mul_of_norm_embedding_le (a a' : 𝓞 L) (h : ‖io a‖ ≤ ‖io a'‖) : ∃ s c : 𝓞 L, ‖io s‖ = 1 ∧ s * a = a' * c := by
  obtain ⟨s, hs, c, h1 | h1⟩ := exists_notMem_padicNormPrime_mul_dvd_total io a a'
  · exact ⟨s, c, norm_eq_one_of_notMem_padicNormPrime io hs, h1⟩
  · rcases eq_or_ne a' 0 with rfl | ha'
    · have ha : a = 0 := by
        have h0 : ‖io a‖ ≤ 0 := by rw [embedding_integer_zero, norm_zero] at h; exact h
        have h5 := norm_le_zero_iff.mp h0
        rw [map_eq_zero] at h5
        exact RingOfIntegers.ext (h5.trans (map_zero (algebraMap (𝓞 L) L)).symm)
      exact ⟨1, 0, by rw [embedding_integer_one, norm_one], by rw [ha, mul_zero, mul_zero]⟩
    · have hn : ‖io a'‖ = ‖io a‖ * ‖io c‖ := by
        have h5 := congrArg (fun z : 𝓞 L => ‖io z‖) h1
        simp only [norm_embedding_integer_mul, norm_eq_one_of_notMem_padicNormPrime io hs, one_mul] at h5
        exact h5
      have hpos : 0 < ‖io a'‖ := by
        rw [norm_pos_iff, map_ne_zero]
        intro h0
        exact ha' (RingOfIntegers.ext (h0.trans (map_zero (algebraMap (𝓞 L) L)).symm))
      have hc : ‖io c‖ = 1 := by
        refine le_antisymm (norm_embedding_integer_le_one₃ io c) ?_
        have h6 : ‖io a'‖ ≤ ‖io a'‖ * ‖io c‖ := by
          calc ‖io a'‖ = ‖io a‖ * ‖io c‖ := hn
            _ ≤ ‖io a'‖ * ‖io c‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        exact (le_mul_iff_one_le_right hpos).mp h6
      exact ⟨c, s, hc, by linear_combination -h1⟩

theorem exists_unit_denominator_of_norm_le_one₂ (x : L) (h : ‖io x‖ ≤ 1) : ∃ s c : 𝓞 L, ‖io s‖ = 1 ∧ (s : L) * x = c := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  have hb0 : algebraMap (𝓞 L) L b ≠ 0 := by
    first
    | exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    | exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr (nonZeroDivisors.ne_zero hb)
  have hib : io (algebraMap (𝓞 L) L b) ≠ 0 := (map_ne_zero io).mpr hb0
  have hle : ‖io a‖ ≤ ‖io b‖ := by
    rw [map_div₀, norm_div, div_le_one (norm_pos_iff.mpr hib)] at h
    exact h
  obtain ⟨s, c, hs, hsc⟩ := exists_unit_mul_eq_mul_of_norm_embedding_le io a b hle
  refine ⟨s, c, hs, ?_⟩
  have h7 := congrArg (algebraMap (𝓞 L) L) hsc
  rw [map_mul, map_mul] at h7
  rw [mul_div_assoc', div_eq_iff hb0]
  linear_combination h7

theorem exists_common_unit_denominator {ι : Type} [Finite ι] (x : ι → L) (h : ∀ i, ‖io (x i)‖ ≤ 1) : ∃ (s : 𝓞 L) (c : ι → 𝓞 L), ‖io s‖ = 1 ∧ ∀ i, s * x i = c i := by
  classical
  haveI := Fintype.ofFinite ι
  choose sf cf hsf hcf using fun i => exists_unit_denominator_of_norm_le_one₂ io (x i) (h i)
  refine ⟨∏ i, sf i, fun i => (∏ j ∈ Finset.univ.erase i, sf j) * cf i, ?_, ?_⟩
  · rw [embedding_integer_prod, norm_prod]
    exact Finset.prod_eq_one (fun i _ => hsf i)
  · intro i
    rw [← Finset.mul_prod_erase Finset.univ sf (Finset.mem_univ i)]
    simp only [ringOfIntegers_coe_mul₂]
    rw [← hcf i]
    ring

theorem exists_padic_uniformizer_integer : ∃ t : 𝓞 L, ‖io t‖ < 1 ∧ ∀ a : 𝓞 L, ‖io a‖ < 1 → ‖io a‖ ≤ ‖io t‖ := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (padicNormPrime io) : (padicNormPrime io).FG)
  obtain ⟨t, ht, hmax⟩ := (insert ((p : ℕ) : 𝓞 L) S).exists_max_image (fun g => ‖io g‖)
    (Finset.insert_nonempty _ _)
  have hSI : ∀ g ∈ insert ((p : ℕ) : 𝓞 L) S, g ∈ padicNormPrime io := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact natCast_p_mem_padicNormPrime io
    · rw [← hS]; exact Submodule.subset_span hg
  refine ⟨t, hSI t ht, fun a ha => ?_⟩
  have haI : a ∈ Submodule.span (𝓞 L) (S : Set (𝓞 L)) := by rw [hS]; exact ha
  clear ha
  induction haI using Submodule.span_induction with
  | mem x hx => exact hmax x (Finset.mem_insert_of_mem hx)
  | zero => rw [embedding_integer_zero, norm_zero]; exact norm_nonneg _
  | add x y _ _ hx hy =>
      rw [embedding_integer_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | smul r x _ hx =>
      rw [smul_eq_mul, norm_embedding_integer_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_integer_le_one₃ io r)).trans hx

def padicNormPowerIdeal (r : ℕ) : Ideal (𝓞 L) where
  carrier := {a | ‖io a‖ ≤ ((p : ℝ) ^ r)⁻¹}
  add_mem' {a b} ha hb := by
    show ‖io ((a + b : 𝓞 L) : L)‖ ≤ _
    rw [embedding_integer_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by
    show ‖io ((0 : 𝓞 L) : L)‖ ≤ _
    rw [embedding_integer_zero, norm_zero]; positivity
  smul_mem' c a ha := by
    show ‖io ((c * a : 𝓞 L) : L)‖ ≤ _
    rw [norm_embedding_integer_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_embedding_integer_le_one₃ io c)).trans ha

theorem exists_near_one_p_pow_dvd_mul (r : ℕ) : ∃ j : 𝓞 L, ‖io (j - 1)‖ ≤ ((p : ℝ) ^ r)⁻¹ ∧ ∀ a : 𝓞 L, ‖io a‖ ≤ ((p : ℝ) ^ r)⁻¹ → ((p ^ r : ℕ) : 𝓞 L) ∣ j * a := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (padicNormPowerIdeal io r) : (padicNormPowerIdeal io r).FG)
  have hg : ∀ g ∈ S, ∃ s c : 𝓞 L, ‖io s‖ = 1 ∧ s * g = ((p ^ r : ℕ) : 𝓞 L) * c := by
    intro g hg
    have hgN : g ∈ padicNormPowerIdeal io r := by rw [← hS]; exact Submodule.subset_span hg
    exact exists_unit_mul_eq_mul_of_norm_embedding_le io g _ (by rw [norm_embedding_integer_p_pow]; exact hgN)
  choose! sf cf hsf hcf using hg
  have hs1 : ‖io ((∏ g ∈ S, sf g : 𝓞 L) : L)‖ = 1 := by
    rw [embedding_integer_prod, norm_prod]; exact Finset.prod_eq_one hsf
  have hdiv : ∀ a ∈ padicNormPowerIdeal io r, ((p ^ r : ℕ) : 𝓞 L) ∣ (∏ g ∈ S, sf g) * a := by
    intro a ha
    rw [← hS] at ha
    induction ha using Submodule.span_induction with
    | mem g hg =>
        refine ⟨(∏ x ∈ S.erase g, sf x) * cf g, ?_⟩
        rw [← Finset.mul_prod_erase S sf hg]
        linear_combination (∏ x ∈ S.erase g, sf x) * hcf g hg
    | zero => rw [mul_zero]; exact dvd_zero _
    | add x y _ _ hx hy => rw [mul_add]; exact dvd_add hx hy
    | smul c x _ hx => rw [smul_eq_mul, mul_left_comm]; exact dvd_mul_of_dvd_right hx _
  have hpN : ((p ^ r : ℕ) : 𝓞 L) ∈ padicNormPowerIdeal io r := by
    show ‖io (((p ^ r : ℕ) : 𝓞 L) : L)‖ ≤ _
    rw [norm_embedding_integer_p_pow]
  have hN : padicNormPowerIdeal io r ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpN
    have h2 := congrArg (fun z : 𝓞 L => ‖io z‖) hpN
    simp only [norm_embedding_integer_p_pow, embedding_integer_zero, norm_zero] at h2
    have h3 : (0 : ℝ) < ((p : ℝ) ^ r)⁻¹ := by
      have := (Fact.out : p.Prime).pos
      positivity
    linarith
  haveI : Finite (𝓞 L ⧸ padicNormPowerIdeal io r) := Ideal.finiteQuotientOfFreeOfNeBot _ hN
  have hinj : Function.Injective
      (fun q : 𝓞 L ⧸ padicNormPowerIdeal io r => Ideal.Quotient.mk (padicNormPowerIdeal io r) (∏ g ∈ S, sf g) * q) := by
    intro q1 q2 hq
    obtain ⟨y1, rfl⟩ := Ideal.Quotient.mk_surjective q1
    obtain ⟨y2, rfl⟩ := Ideal.Quotient.mk_surjective q2
    simp only [← map_mul, Ideal.Quotient.eq] at hq ⊢
    rw [← mul_sub] at hq
    change ‖io (((∏ g ∈ S, sf g) * (y1 - y2) : 𝓞 L) : L)‖ ≤ _ at hq
    change ‖io ((y1 - y2 : 𝓞 L) : L)‖ ≤ _
    rwa [norm_embedding_integer_mul, hs1, one_mul] at hq
  obtain ⟨q, hq⟩ := Finite.injective_iff_surjective.mp hinj 1
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨(∏ g ∈ S, sf g) * y, ?_, fun a ha => ?_⟩
  · have h1 : (∏ g ∈ S, sf g) * y - 1 ∈ padicNormPowerIdeal io r := by
      rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hq
    change ‖io (((∏ g ∈ S, sf g) * y - 1 : 𝓞 L) : L)‖ ≤ _ at h1
    rw [← ringOfIntegers_coe_sub_one]
    exact h1
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (hdiv a ha) y


end MumfordTateTateForms.LU
