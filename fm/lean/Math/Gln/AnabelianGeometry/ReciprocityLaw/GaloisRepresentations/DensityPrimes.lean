import Gln.AnabelianGeometry.ReciprocityLaw.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.DensitySeries
import Gln.Results.Clauses.IntegralRepresentations.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Density
open NumberField IsDedekindDomain Filter Topology Asymptotics Matrix

variable (K : Type) [Field K] [NumberField K]

abbrev placeNorm : Place K → ℕ := fun v => v.asIdeal.absNorm

theorem placeNorm_pos (v : Place K) : 0 < placeNorm K v :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)

variable {K} in
theorem card_le_finrank {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R (𝓞 K)]
    [Module.Finite R (𝓞 K)] [Module.IsTorsionFree R (𝓞 K)] (v : Place K) (t : Finset (Place K))
    (ht : ∀ w ∈ t, w.asIdeal.under R = v.asIdeal.under R) : t.card ≤ Module.finrank R (𝓞 K) := by
  rw [← Ideal.sum_ramification_inertia_eq_finrank (v.asIdeal.under R) (𝓞 K), ← Fintype.card_coe]
  refine (Fintype.card_le_of_injective (β := (v.asIdeal.under R).primesOver (𝓞 K))
    (fun w : t => ⟨w.1.asIdeal, w.1.isPrime, ⟨(ht w w.2).symm⟩⟩)
    fun w w' h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))).trans ?_
  rw [Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun q _ => Nat.mul_pos (q.1.ramificationIdx_pos R) (q.1.inertiaDeg_pos R)

theorem northcott_id : Northcott (id : ℕ → ℕ) := ⟨Set.finite_le_nat⟩

theorem count_primes (x : ℕ) : count id {p : ℕ | p.Prime} x = x.primeCounting := by
  rw [count, ← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 2
  ext p
  simp [Nat.mem_primesLE, and_comm]

theorem converges_primes : Converges id {p : ℕ | p.Prime} :=
  ⟨fun _ => Nat.Prime.pos, fun _ hs => Nat.Primes.summable_rpow.2 (neg_lt_neg hs)⟩

variable {K} in
theorem count_isBigO_primes (S : Set (Place K)) :
    count (placeNorm K) S =O[atTop] count id {p : ℕ | p.Prime} := by
  have := northcott_id
  refine .of_bound (Module.finrank ℤ (𝓞 K)) (.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, abs_count]
  refine count_le_mul_count (fun v : Place K => (v.asIdeal.under ℤ).absNorm) _ (fun v _ => ?_)
    (fun v => Nat.le_of_dvd (placeNorm_pos K v) (Int.absNorm_under_dvd_absNorm _))
    (fun v t ht => card_le_finrank v t fun w hw => ?_) x
  · have : NeZero v.asIdeal := ⟨v.ne_bot⟩
    exact Nat.absNorm_under_prime _
  · rw [← Int.ideal_span_absNorm_eq_self (w.asIdeal.under ℤ), ht w hw, Int.ideal_span_absNorm_eq_self]

variable {K} in
theorem converges (S : Set (Place K)) : Converges (placeNorm K) S :=
  have := northcott_id
  converges_primes.of_isBigO (fun v _ => placeNorm_pos K v) (count_isBigO_primes S)

variable (h : IntegralRep.Main)
include h

theorem exists_sum_log_isLittleO : ∃ (S : Set (Place K)) (m : ℕ), 0 < m ∧
    (fun x : ℝ => (∑ᶠ v ∈ {v ∈ S | (placeNorm K v : ℝ) ≤ x}, Real.log (placeNorm K v)) - m * x)
      =o[atTop] fun x => x := by
  have H := h K 2
  obtain ⟨ρ, hρ, he⟩ := H.basics.cyclotomic 0
  simp only [pow_zero, one_smul] at hρ
  obtain ⟨c⟩ := H.basics.series ρ
  obtain ⟨w, hw⟩ := H.purity 1 ρ ⟨_, he⟩ c
  have hl : IsLeast {θ : ℝ | ρ.HasExponent θ} ((0 : ℕ) / 2) :=
    ⟨by simpa using he, fun θ hθ => le_trans (by gcongr; omega) ((hw.exponent one_pos).2 hθ)⟩
  obtain ⟨a, ha, hO⟩ := (H.riemann 1 ρ 0 hl c).primeSum
  refine ⟨{v | ρ.IsGood v}, c.count 0, ?_, ?_⟩
  · have hr : 0 < c.r := Nat.pos_of_ne_zero fun hr =>
      bot_ne_top (c.first.symm.trans ((congrArg c.V (Fin.ext hr.symm)).trans c.last))
    obtain ⟨π, hπ, -⟩ := c.quotient ⟨0, hr⟩
    refine Finite.card_pos_iff.2 ⟨⟨0, hr⟩, fun σ => Matrix.ext_iff_mulVec.2 fun y => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hπ.onto.ge (Submodule.mem_top (x := y))
    simpa [hρ] using (hπ.comm σ x hx).symm
  · have ha1 (v) (hv : ρ.IsGood v) : a v = 1 := by
      obtain ⟨σ, hσ⟩ := H.basics.frobenius v
      simpa [hρ] using (ha v σ hv hσ).symm
    refine (hO.trans_isLittleO ?_).congr_left fun x => ?_
    · refine ((isBigO_refl (fun x : ℝ => x ^ (2⁻¹ : ℝ)) atTop).mul_isLittleO
        (isLittleO_log_rpow_rpow_atTop 2 (s := 2⁻¹) (by norm_num))).congr' (by simp) ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_add hx]
      norm_num
    · congr 1
      · exact finsum_mem_congr rfl fun v hv => by simp [ha1 v hv.1, IntegralRep.norm]
      · simp

theorem primes_isBigO_count : count id {p : ℕ | p.Prime} =O[atTop] count (placeNorm K) .univ := by
  obtain ⟨S, m, hm, ho⟩ := exists_sum_log_isLittleO K h
  refine .of_bound ((Real.log 4 + 1) * 2) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((ho.bound one_half_pos).and
    ((Chebyshev.eventually_primeCounting_le one_pos).and (eventually_gt_atTop 1)))]
    with x ⟨h1, h2, hx⟩
  have hlog := Real.log_pos hx
  have h3 : ∑ᶠ (v) (_ : v ∈ S ∧ placeNorm K v ≤ x), Real.log (placeNorm K v) ≤
      count (placeNorm K) S x * Real.log x := by
    refine (finsum_mem_eq_finite_toFinset_sum _ (finite_below (placeNorm K) S x)).trans_le ?_
    rw [count, Set.ncard_eq_toFinset_card _ (finite_below ..), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun v hv => Real.log_le_log
      (Nat.cast_pos.2 (placeNorm_pos K v)) (Nat.cast_le.2 ((Set.Finite.mem_toFinset _).1 hv).2)
  have h4 := count_mono (placeNorm K) S.subset_univ (le_refl x)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [Real.norm_eq_abs, abs_count, Nat.cast_le, Nat.abs_cast, Nat.floor_natCast] at h1 h2 ⊢
  rw [count_primes, mul_assoc]
  refine h2.trans ?_
  rw [mul_div_assoc]
  gcongr
  rw [div_le_iff₀ hlog]
  nlinarith [(abs_le.1 h1).1]

theorem tendsto_count : Tendsto (count (placeNorm K) .univ) atTop atTop := by
  obtain ⟨c, hc, hb⟩ := (primes_isBigO_count K h).exists_pos
  refine (tendsto_const_mul_atTop_of_pos hc).1 (tendsto_atTop_mono' _ ?_
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting))
  exact hb.bound.mono fun x hx => by simpa [count_primes] using hx

theorem tendsto_series : Tendsto (series (placeNorm K) .univ) (𝓝[>] 1) atTop :=
  have := northcott_id
  (converges _).tendsto_of_isBigO converges_primes.pos (primes_isBigO_count K h)
    (converges_primes.tendsto_atTop fun hs =>
      Nat.Primes.not_summable_one_div (hs.congr fun _ => (one_div _).symm))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.Density
