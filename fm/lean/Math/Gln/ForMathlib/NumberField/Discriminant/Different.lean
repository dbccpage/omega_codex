import Gln.ForMathlib.Field.FiniteExtension.TraceDual
import Gln.ForMathlib.Valuation.Inertia.Lift
import Gln.ForMathlib.Valuation.Interpolation
import Gln.ForMathlib.NumberField.Discriminant.Basic
import Gln.ForMathlib.NumberField.Place.ValuationRing
later_mathlib

open Module Function Real IsDedekindDomain NumberField

variable {F K L : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field L]
  [NumberField L] [Algebra K L]

namespace IsDedekindDomain.HeightOneSpectrum

variable (K) in
noncomputable def differentExponent (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L))

variable (K L) in
@[fun_prop] theorem hasFiniteSupport_differentExponent :
    HasFiniteSupport fun w : HeightOneSpectrum (𝓞 L) ↦ (w.differentExponent K : ℝ) :=
  hasFiniteSupport_multiplicity differentIdeal_ne_bot

variable (w : HeightOneSpectrum (𝓞 L))

theorem le_differentExponent_iff {n : ℕ} :
    n ≤ w.differentExponent K ↔ w.asIdeal ^ n ∣ differentIdeal (𝓞 K) (𝓞 L) :=
  (FiniteMultiplicity.of_prime_left w.prime differentIdeal_ne_bot).pow_dvd_iff_le_multiplicity.symm

omit [NumberField K] in
theorem pow_ramificationIdx_dvd_map_under : w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 K) ∣
    (w.under (𝓞 K)).asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
  let v := w.under (𝓞 K)
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal w.asIdeal
    (Ideal.map_ne_bot_of_ne_bot v.ne_bot)]
  exact pow_multiplicity_dvd _ _

theorem ramificationIdx_le_differentExponent_add_one :
    w.asIdeal.ramificationIdx (𝓞 K) ≤ w.differentExponent K + 1 := by
  rw [← Nat.sub_le_iff_le_add, le_differentExponent_iff]
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) w.asIdeal _ (w.under (𝓞 K)).ne_bot
    w.pow_ramificationIdx_dvd_map_under

theorem differentExponent_eq_zero_iff :
    w.differentExponent K = 0 ↔ w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  rw [← Nat.lt_one_iff, ← not_le, le_differentExponent_iff, pow_one, not_dvd_differentIdeal_iff,
    Ideal.ramificationIdx_eq_one_iff]

theorem ramificationIdx_mul_differentExponent_le [Algebra F K] [Algebra F L] [IsScalarTower F K L] :
    w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).differentExponent F ≤
      w.differentExponent F := by
  grw [le_differentExponent_iff, differentIdeal_eq_differentIdeal_mul_differentIdeal _ (𝓞 K),
    pow_mul, w.pow_ramificationIdx_dvd_map_under, ← Ideal.map_pow, ← dvd_mul_left]
  exact map_dvd (Ideal.mapHom _) (pow_multiplicity_dvd _ _)

theorem _root_.NumberField.forall_isIntegral_trace_mul_iff {x : L} :
    (∀ z : 𝓞 L, IsIntegral ℤ (Algebra.trace K L (x * z))) ↔
      ∀ v : HeightOneSpectrum (𝓞 L), v.valuation L x ≤ .exp (v.differentExponent K : ℤ) := by
  obtain rfl | ne := eq_or_ne x 0
  · simp [isIntegral_zero]
  let 𝔇 : FractionalIdeal (nonZeroDivisors (𝓞 L)) L := differentIdeal (𝓞 K) (𝓞 L)
  have count_eq (v) : 𝔇.count L v = v.differentExponent K := by
    rw [FractionalIdeal.count_coeIdeal L v differentIdeal_ne_bot,
      Ideal.count_associates_factors_eq differentIdeal_ne_bot v.isPrime v.ne_bot,
      count_normalizedFactors_eq_multiplicity differentIdeal_ne_bot, differentExponent]
  calc _ ↔ x ∈ 𝔇⁻¹ := by
        rw [show 𝔇 = _ from coeIdeal_differentIdeal (𝓞 K) K L (𝓞 L), inv_inv,
          FractionalIdeal.mem_dual (one_ne_zero' (FractionalIdeal (nonZeroDivisors (𝓞 L)) L))]
        simp [FractionalIdeal.mem_one_iff, IsIntegralClosure.isIntegral_iff (A := 𝓞 K)
          (R := ℤ) (B := K)]
    _ ↔ _ := by
        rw [𝔇⁻¹.mem_iff_forall_count_le_ord (by simp [𝔇, differentIdeal_ne_bot]) ne]
        simp [FractionalIdeal.count_inv, count_eq, le_ord_iff _ ne]

section LocalTrace

variable {w} {Ω : Type*} [Field Ω] [Algebra K Ω] {O : ValuationSubring Ω}
  (trace_eq : ∀ x, algebraMap K Ω (Algebra.trace K L x) = ∑ σ : L →ₐ[K] Ω, σ x)
include trace_eq

theorem sum_embeddings_above_mem {S : Finset (L →ₐ[K] Ω)}
    (hS : ∀ σ, σ ∈ S ↔ O.comap σ = (w.valuation L).valuationSubring) {u : L}
    (hu : w.valuation L u ≤ .exp (w.differentExponent K : ℤ)) : ∑ σ ∈ S, σ u ∈ O := by
  classical
  obtain ⟨y, near⟩ :=
    exists_valuation_sub_le_of_finite_range (n := 0) hasFiniteSupport_zero (a := Pi.single w u)
    ((Set.toFinite {u, 0}).subset (by grind))
  have principal : w.valuation L (y - u) ≤ 1 := by simpa using near w
  have regular (v) (ne : v ≠ w) : v.valuation L y ≤ 1 := by simpa [ne] using near v
  have pole (v : HeightOneSpectrum (𝓞 L)) : v.valuation L y ≤ .exp (v.differentExponent K : ℤ) := by
    obtain rfl | ne := eq_or_ne v w
    · simpa using (v.valuation L).map_add_le (principal.trans (by simp)) hu
    · exact (regular v ne).trans (by simp)
  have above (σ) (hσ : σ ∈ S) : σ (y - u) ∈ O :=
    (mem_iff_valuation_le_one_of_comap_eq ((hS σ).1 hσ)).2 principal
  have other (σ) (hσ : σ ∈ Sᶜ) : σ y ∈ O := by
    obtain top | proper := eq_or_ne (O.comap (σ : L →+* Ω)) ⊤
    · exact top.ge (ValuationSubring.mem_top _)
    obtain ⟨v, hv⟩ := ValuationSubring.exists_heightOneSpectrum_eq_of_ne_top proper
    have ne : v ≠ w := fun eq ↦ Finset.mem_compl.1 hσ ((hS σ).2 (eq ▸ hv))
    exact (mem_iff_valuation_le_one_of_comap_eq hv).2 (regular v ne)
  have trace : ∑ σ ∈ S, σ y + ∑ σ ∈ Sᶜ, σ y ∈ O := by
    rw [Finset.sum_add_sum_compl, ← trace_eq]
    simpa using O.map_mem_of_isIntegral _ (by simp) (forall_isIntegral_trace_mul_iff.2 pole 1)
  simpa using sub_mem (sub_mem trace (sum_mem other)) (sum_mem above)

theorem exists_different_dvd_prod_sub {ι : L →ₐ[K] Ω}
    (hO : O.comap ι = (w.valuation L).valuationSubring) {κ : Type*} {T : Set κ} {x : κ → L}
    {y : κ → Ω} (hx : ∀ k, ι (x k) ∈ O)
    (covers : ∀ σ ≠ ι, (∀ z, ι z ∈ O → O.valuation (σ z - ι z) < 1) → ∃ k ∈ T, σ (x k) = y k) :
    ∃ (c : L) (s : Finset κ), w.ord c = w.differentExponent K ∧ ↑s ⊆ T ∧
      ∏ k ∈ s, O.valuation (ι (x k) - y k) ≤ O.valuation (ι c) := by
  classical
  let A := (w.valuation L).valuationSubring
  let χ (σ : {σ : L →ₐ[K] Ω // O.comap σ = A}) : A →* Ω := (σ.1 : L →+* Ω).comp A.subtype
  have integral (σ a) : O.valuation (χ σ a) ≤ 1 := O.valuation_le_one ⟨_, σ.2.ge a.2⟩
  obtain ⟨c, ne, ord_c⟩ := w.exists_ord_eq L (w.differentExponent K)
  have trace (a : A) : O.valuation (∑ σ, σ.1 c⁻¹ * χ σ a) ≤ 1 := by
    have pole : w.valuation L (c⁻¹ * a) ≤ .exp (w.differentExponent K : ℤ) := by
      simpa [w.valuation_eq_exp_neg_ord ne, ord_c] using mul_le_mul_right a.2 (w.valuation L c⁻¹)
    simpa [χ, Finset.sum_subtype (F := inferInstance) _ (Finset.mem_filter_univ ·)] using
      sum_embeddings_above_mem trace_eq Finset.mem_filter_univ pole
  obtain ⟨s, subset, le : O.valuation (ι c⁻¹) * ∏ k ∈ s, O.valuation (ι (x k) - y k) ≤ 1⟩ :=
    O.valuation.exists_map_mul_prod_sub_le integral trace ⟨ι, hO⟩ (x := fun k ↦ ⟨x k, hO.le (hx k)⟩)
      fun σ ne near ↦ covers σ (Subtype.coe_ne_coe.2 ne) fun z hz ↦ near ⟨z, hO.le hz⟩
  exact ⟨c, s, ord_c, subset, by simpa [inv_mul_le_one₀, zero_lt_iff, ne] using le⟩

end LocalTrace

theorem differentExponent_lt_add_ord_lcmUpto : w.differentExponent K <
    w.asIdeal.ramificationIdx (𝓞 K) + w.ord ((finrank K L).lcmUpto : L) := by
  classical
  let ι := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  obtain ⟨O, hO⟩ := w.exists_valuationSubring_comap_eq (ι : L →+* AlgebraicClosure L)
  let S : Finset (L →ₐ[K] AlgebraicClosure L) := {σ | O.comap σ = (w.valuation L).valuationSubring}
  have pos : 0 < S.card := Finset.card_pos.2 ⟨ι, by simpa [S] using hO⟩
  have ord_le : w.ord (S.card : L) ≤ w.ord ((finrank K L).lcmUpto : L) :=
    w.ord_natCast_le_of_dvd (Nat.lcmUpto_ne_zero _) <|
      Finset.dvd_lcm (Finset.mem_Icc.2 ⟨pos, S.card_le_univ.trans_eq (AlgHom.card ..)⟩)
  by_contra! large
  obtain ⟨c, ne, ord_c⟩ := (w.under (𝓞 K)).exists_ord_eq K (-1)
  have pole : w.ord (algebraMap K L c) = -w.asIdeal.ramificationIdx (𝓞 K) := by
    simp [w.ord_algebraMap, ord_c]
  have trace_mem : ∑ σ ∈ S, σ (algebraMap K L c / S.card) ∈ O := by
    refine sum_embeddings_above_mem (w := w) (fun _ ↦ trace_eq_sum_embeddings _) (by simp [S]) ?_
    rw [← neg_neg (w.differentExponent K : ℤ), ← w.le_ord_iff (by simp [ne, pos.ne']),
      w.ord_div (by simpa) (by simp [pos.ne']), pole]
    omega
  have integral : 0 ≤ w.ord (algebraMap K L c) := by
    rw [ord_nonneg_iff, ← mem_iff_valuation_le_one_of_comap_eq hO]
    simpa [mul_div_cancel₀, pos.ne'] using trace_mem
  have := w.asIdeal.ramificationIdx_pos (𝓞 K)
  omega

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField

variable (K L) in
theorem logRootDiscr_eq_add_primeAverage : logRootDiscr L = logRootDiscr K +
    primeAverage fun w : HeightOneSpectrum (𝓞 L) ↦ w.differentExponent K := by
  have different_ne_bot : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have discr_eq : |(discr L : ℝ)| =
      Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) * |(discr K : ℝ)| ^ finrank K L := by
    simpa [Nat.cast_natAbs] using congrArg (Nat.cast : ℕ → ℝ)
      (natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L))
  have : 0 < finrank K L := finrank_pos
  unfold HeightOneSpectrum.differentExponent logRootDiscr
  rw [primeAverage_multiplicity different_ne_bot, discr_eq,
    log_mul (by simpa [Ideal.absNorm_eq_zero_iff] using different_ne_bot) (by simp [discr_ne_zero]),
    log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field

variable (K) in
theorem logRootDiscr_eq_primeAverage :
    logRootDiscr K = primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ v.differentExponent ℚ := by
  rw [logRootDiscr_eq_add_primeAverage ℚ K, logRootDiscr_rat, zero_add]

variable (K) in
noncomputable abbrev Place.differentSize : Place L → ℝ := divisorSize (·.differentExponent K)

variable (K L) in
theorem placeAverage_differentSize :
    placeAverage (fun w : Place L ↦ w.differentSize K) = logRootDiscr L - logRootDiscr K := by
  simp [logRootDiscr_eq_add_primeAverage K L]

theorem differentIdeal_int_eq : differentIdeal ℤ (𝓞 F) = differentIdeal (𝓞 ℚ) (𝓞 F) := by
  have top : differentIdeal ℤ (𝓞 ℚ) = ⊤ :=
    Ideal.absNorm_eq_one_iff.1 (by simp [absNorm_differentIdeal ℚ])
  simp [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 ℚ) (𝓞 F), top, Ideal.map_top]

variable (F) in
noncomputable abbrev inverseDifferent : Submodule (𝓞 F) F := Submodule.traceDual ℤ ℚ 1

theorem mem_inverseDifferent {z : F} :
    z ∈ inverseDifferent F ↔ ∀ x : 𝓞 F, ∃ c : ℤ, Algebra.trace ℚ F (z * x) = c := by
  simp [Submodule.mem_traceDual, Submodule.mem_one, eq_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 F))

theorem traceDual_mem_inverseDifferent (i) :
    (ω.localizationLocalization ℚ (nonZeroDivisors ℤ) F).traceDual i ∈ inverseDifferent F :=
  mem_inverseDifferent.2 fun x ↦
    ⟨_, (Basis.trace_traceDual_mul_eq_repr ..).trans
      (ω.localizationLocalization_repr_algebraMap ℚ _ F x i)⟩

open Classical in
theorem exists_sum_mul_eq_ite (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] :
    ∃ γ : ι → 𝓞 F, ∀ σ τ : F →+* Ω,
      ∑ i, σ (ω i) * τ (γ i) = if σ = τ then (discr F : Ω) else 0 := by
  set b := ω.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  have mem_inv : (discr F : F) ∈ 1 / inverseDifferent F :=
    (coeSubmodule_differentIdeal ℤ ℚ _).le ⟨_, discr_mem_differentIdeal F _, by simp⟩
  have integral (i) : ∃ γ : 𝓞 F, γ = discr F * b.traceDual i := Submodule.mem_one.1
    (Submodule.mem_div_iff_forall_mul_mem.1 mem_inv _ (traceDual_mem_inverseDifferent ω i))
  choose γ hγ using integral
  refine ⟨γ, fun σ τ ↦ ?_⟩
  have diagonal : ∑ i, σ (ω i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
    simpa [b, DFunLike.ext_iff] using b.sum_apply_mul_apply_traceDual σ.toRatAlgHom τ.toRatAlgHom
  calc ∑ i, σ (ω i) * τ (γ i)
      = discr F * ∑ i, σ (ω i) * τ (b.traceDual i) := by simp [hγ, Finset.mul_sum, mul_left_comm]
    _ = _ := by simp [diagonal]

end NumberField
