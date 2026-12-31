import Gln.GaussianModel.AbcAndZeta.WittVanishing.CriticalValue.SmallMultiples
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Finset MvPolynomial SetLike

noncomputable section

namespace WittVanishing.IntegerVarPolynomial

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {j k k' n n' : ℕ}
  {Θ Θ' Γ : IntegerVarPolynomial F}

def shortRelations (S : Finset (𝓞 F)) (Y : ℝ) (n k : ℕ) : Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {c | IsShort ℤ S Y k c ∧ c ∈ vanishingIdealAt ^ n}

theorem shortRelations_mono (hY : 1 ≤ Y) (hn : n' ≤ n) (hk : k ≤ k') :
    shortRelations S Y n k ≤ shortRelations S Y n' k' :=
  Submodule.span_mono fun _ ⟨short, vanishes⟩ =>
    ⟨short.mono hY hk, Ideal.pow_le_pow_right hn vanishes⟩

theorem mul_mem_shortRelations (h : Θ ∈ shortRelations S Y n k)
    (h' : Θ' ∈ shortRelations S Y n' k') :
    Θ * Θ' ∈ shortRelations S Y (n + n') (k + k') := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_))
    (Submodule.mul_mem_mul h h')
  rintro _ ⟨c, ⟨short, vanishes⟩, c', ⟨short', vanishes'⟩, rfl⟩
  exact ⟨short.mul short',
    (pow_add vanishingIdealAt n n').ge (Ideal.mul_mem_mul vanishes vanishes')⟩

omit [NumberField F] in
theorem taylor_mem_ofDegreeLE (hΘ : Θ ∈ ofDegreeLE F S j) : taylor (↑) Θ ∈ ofDegreeLE F S j := by
  suffices ∀ m ∈ exponents S j, taylor (↑) (monomial m (1 : F)) ∈ ofDegreeLE F S j from
    ((taylor _).toLinearMap.map_span_le _ _).2 (Set.forall_mem_image.2 this)
      (Submodule.mem_map_of_mem hΘ)
  intro m hm
  obtain ⟨subset, degree_le⟩ := support_subset_and_degree_le hm
  have linear (x) (hx : x ∈ m.support) : X x + C (x : F) ∈ ofDegreeLE F S 1 :=
    add_mem (X_mem_ofDegreeLE (subset hx)) (C_mem_ofDegreeLE _)
  have product : ∏ x ∈ m.support, (X x + C (x : F)) ^ m x ∈ ofDegreeLE F S m.degree := by
    simpa using! prod_pow_mem_graded _ _ _ m linear
  simpa [taylor_monomial, Finsupp.prod] using ofDegreeLE_mono degree_le subset_rfl product

variable (hS : BoundsHouses S Y)
include hS

theorem exists_near_of_mem_shortRelations (hΘ : Θ ∈ shortRelations S Y n k) :
    ∃ c ∈ ofDegreeLE ℤ S k, c ∈ vanishingIdealAt ^ n ∧ houseNorm (c - Θ) ≤ Y ^ (2 * k) := by
  let T := {c | IsShort ℤ S Y k c ∧ c ∈ vanishingIdealAt ^ n}
  have le : .span ℚ T ≤ ofDegreeLE ℚ S k :=
    Submodule.span_le.2 fun c hc => mem_ofDegreeLE_of_tower ℚ hc.1.mem
  have : FiniteDimensional ℚ (ofDegreeLE ℚ S k) := .span_of_finite ℚ (Set.toFinite _)
  have := Submodule.finiteDimensional_of_le le
  have finrank_le : finrank ℚ (Submodule.span ℚ T) ≤ #(exponents S k) := by
    grw [Submodule.finrank_mono le, ofDegreeLE, finrank_span_le_ncard _ (Set.toFinite _),
      Set.ncard_image_le, Set.ncard_coe_finset]
  obtain ⟨v, hv, span_eq, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ T
  obtain ⟨θ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (span_eq.ge hΘ)
  have error_le (i) : houseNorm (round (θ i) • v i - θ i • v i) ≤ Y ^ k := by
    have round_le : house (algebraMap ℚ F (round (θ i) - θ i)) ≤ 1 :=
      house_le_iff_forall_embedding.2 fun σ => by
        rw [eq_ratCast, map_ratCast, Complex.norm_ratCast, ← Rat.cast_abs, abs_sub_comm]
        exact_mod_cast (abs_sub_round _).trans one_half_lt_one.le
    grw [← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, houseNorm_smul_le, round_le, one_mul,
      (hv i).1.norm_le]
  have one_le := hS.one_le
  refine ⟨∑ i, round (θ i) • v i, sum_mem fun i _ => zsmul_mem (hv i).1.mem _,
    sum_mem fun i _ => zsmul_mem (hv i).2 _, ?_⟩
  grw [← sum_sub_distrib, GeneralLemmas.map_sum_le_sum, error_le, sum_const, card_fin, nsmul_eq_mul, finrank_le,
    card_exponents_le hS, two_mul, pow_add]

variable (separates : SeparatesConjugates Γ) (Γ_short : IsShort (𝓞 F) S Y k (Γ ^ n))
include separates Γ_short

theorem trace_mul_mem_shortRelations (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE F S j) : trace (Θ * Γ ^ n) ∈ shortRelations S Y n (2 * j + k + 2) := by
  let P := taylor (↑) Θ
  have support : P.support ⊆ exponents S j := (mem_ofDegreeLE.1 (taylor_mem_ofDegreeLE hΘ)).1
  have order : ∀ m ∈ P.support, n ≤ m.degree :=
    (mem_pow_idealOfVars_iff ..).1 (mem_vanishingIdealAt_pow.1 vanishes)
  obtain ⟨b, hb⟩ := hS.exists_basis_isIntegral_house_le
  let M (m) := (taylor ((↑) : 𝓞 F → F)).symm.toAlgHom (monomial m 1)
  have expand : Θ = ∑ m ∈ P.support, ∑ i, b.repr (P.coeff m) i • b i • M m := by
    simp only [← smul_assoc, ← sum_smul, b.sum_repr]
    simp [← map_smul, ← map_sum, M, P]
  have factor_short (x) (hx : x ∈ S) : IsShort (𝓞 F) S Y 2 (X x - C (x : F)) :=
    (isShort_X hS.one_le hx (hS.house_le x hx)).sub hS.two_le
      (isShort_C (z := x) (by simpa using hS.house_le x hx))
  have term_mem {m} (hm : m ∈ P.support) (i) :
      trace (b i • M m * Γ ^ n) ∈ shortRelations S Y n (2 * j + k + 2) := by
    have power : IsShort (𝓞 F) S Y (j * 2) (M m) :=
      isShort_map_monomial hS.one_le (hm := support hm) (by simpa using factor_short)
    have short : IsShort (𝓞 F) S Y (1 + j * 2) (b i • M m) :=
      power.smul (z := ⟨b i, (hb i).1⟩) (by simpa using! (hb i).2)
    have high : b i • M m ∈ vanishingIdealAt ^ n := Submodule.smul_of_tower_mem _ _ <| by
      simp [M, mem_vanishingIdealAt_pow, monomial_mem_pow_idealOfVars_iff, order m hm]
    have near : trace (b i • M m * Γ ^ n) - b i • M m * Γ ^ n ∈ vanishingIdealAt ^ n :=
      separates.trace_mul_pow_sub_mem_vanishingIdeal_pow n _
    exact Submodule.subset_span ⟨((short.mul Γ_short).trace hS.toBoundsDegreeDiscr).mono hS.one_le,
      (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ high)).1 near⟩
  rw [expand]
  simp only [sum_mul, map_sum, smul_mul_assoc (_ : ℚ), map_smul]
  exact sum_mem fun m hm => sum_mem fun i _ => Submodule.smul_mem _ _ (term_mem hm i)

theorem mem_shortRelations_of_one_mem_smallMultiples (hn : 0 < n)
    (small : 1 ∈ smallMultiples S Y (value Γ ^ n) k) (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE ℚ S j) : Θ ∈ shortRelations S Y n (2 * j + n * (2 * k + 2)) := by
  let traces : F →ₗ[ℚ] _ := trace ∘ₗ (LinearMap.toSpanSingleton F _ (Γ ^ n)).restrictScalars ℚ
  have le : smallMultiples S Y (value Γ ^ n) k ≤
      shortRelations S Y 1 (2 * k + 2) ⊔ traces.range := by
    refine Submodule.span_le.2 fun p ⟨hp, q, value_p, q_le⟩ => ?_
    have short : IsShort ℤ S Y (k + k + 1 + 1) (p - trace (q • Γ ^ n)) :=
      (hp.mono hS.one_le).sub hS.two_le ((Γ_short.smul q_le).trace hS.toBoundsDegreeDiscr)
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨short.mono hS.one_le,
      by simp [value_p, separates.value_trace_smul_pow hn]⟩, _, ⟨q, rfl⟩, sub_add_cancel ..⟩
  obtain ⟨ρ, hρ, _, ⟨q, rfl⟩, one_eq : ρ + trace (q • Γ ^ n) = 1⟩ := Submodule.mem_sup.1 (le small)
  have split : Θ * ρ + trace (q • Θ * Γ ^ n) = Θ := by
    rw [smul_mul_assoc, ← mul_smul_comm, trace_mul hΘ, ← mul_add, one_eq, mul_one]
  have trace_mem : trace (q • Θ * Γ ^ n) ∈ shortRelations S Y n (2 * j + k + 2) :=
    trace_mul_mem_shortRelations hS separates Γ_short (Submodule.smul_of_tower_mem _ q vanishes)
      (Submodule.smul_mem _ q (mem_ofDegreeLE_of_tower F hΘ))
  suffices ∀ i ≤ n, Θ ∈ shortRelations S Y i (2 * j + i * (2 * k + 2)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    refine Submodule.span_mono (Set.image_subset_iff.2 fun m hm => ?_) hΘ
    exact ⟨(isShort_monomial hS hm).mono hS.one_le, by simp⟩
  | succ i ih =>
    simpa only [split, add_one_mul i, ← add_assoc] using
      add_mem (mul_mem_shortRelations (ih (by omega)) hρ)
        (shortRelations_mono hS.one_le hi (by omega) trace_mem)

end WittVanishing.IntegerVarPolynomial
