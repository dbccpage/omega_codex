import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Gln.ForMathlib.NumberTheory.Nagell.Principal
import Gln.ForMathlib.NumberTheory.HeckeL.Classes
import Gln.ForMathlib.NumberTheory.HeckeL.Lattice
import Gln.ForMathlib.NumberTheory.HeckeL.Partition
import Gln.ForMathlib.NumberTheory.FrobeniusPrimes.NormCongruence

open scoped NumberField nonZeroDivisors
open NumberField NumberField.mixedEmbedding Ideal Module MeasureTheory

open private norm_mixedEmbedding_eq_absNorm from ForMathlib.NumberTheory.Nagell.Principal

namespace Science.HeckeL

open Science.HeckeCharacters

variable {K : Type*} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

open scoped Classical in
theorem exists_test_function (hq : q ≠ ⊥) {k : ℕ} {W : ℝ → ℝ} (hW : ContDiff ℝ k W)
    {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0) : ∃ (U : Subgroup (𝓞 K)ˣ) (f : mixedSpace K → ℝ),
      (∀ u : (𝓞 K)ˣ, u ∈ U ↔ (u : 𝓞 K) - 1 ∈ q ∧ IsTotallyPositive ((u : 𝓞 K) : K)) ∧
      ContDiff ℝ k f ∧ HasCompactSupport f ∧ ((∀ y, 0 ≤ W y) → (∃ y, W y ≠ 0) → 0 < ∫ x, f x) ∧
      (∀ x, f x ≠ 0 → ε ≤ mixedEmbedding.norm x ∧ ∀ w, 0 < x.1 w) ∧
      ∀ t : ℝ, 0 < t → ∀ γ : 𝓞 K, γ ≠ 0 → IsTotallyPositive (γ : K) →
        HasSum (fun u : U => f (t⁻¹ • mixedEmbedding K ((u.1 : 𝓞 K) * γ : 𝓞 K)))
          (W (absNorm (span {γ}) / t ^ finrank ℚ K)) := by
  obtain ⟨U, hU, hU'⟩ := exists_rayUnits hq
  obtain ⟨ψ, R, p0, p1, p2, p3, p4⟩ := exists_partition U
  let f : mixedSpace K → ℝ := fun x => if ∀ w, 0 < x.1 w then W (mixedEmbedding.norm x) * ψ x else 0
  have hz (x) (hx : mixedEmbedding.norm x ≤ ε ∨ 1 ≤ mixedEmbedding.norm x) : f x = 0 := by
    simp [f, h0 _ hx]
  have hf : ContDiff ℝ k f := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : mixedEmbedding.norm x = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(mixedEmbedding.continuous_norm K).continuousAt.eventually_lt
        continuousAt_const (hx ▸ hε)] with y hy using hz y (.inl hy.le)
    by_cases hp : ∀ w, 0 < x.1 w
    · refine ((hW.contDiffAt.comp x (contDiffAt_mixedNorm hx)).mul
        (p3 k x hx)).congr_of_eventuallyEq ?_
      have : ∀ᶠ y : mixedSpace K in nhds x, ∀ w, 0 < y.1 w := Filter.eventually_all.2 fun w =>
        continuousAt_const.eventually_lt (by fun_prop) (hp w)
      filter_upwards [this] with y hy using ite_eq_left hy
    · push Not at hp
      obtain ⟨w, hw⟩ := hp
      have h1 : x.1 w ≠ 0 := by
        have := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
        rwa [normAtPlace_apply_of_isReal w.2, norm_ne_zero_iff] at this
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ y : mixedSpace K in nhds x, y.1 w < 0 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (lt_of_le_of_ne hw h1)
      filter_upwards [this] with y hy using ite_eq_right fun h => (h w).not_gt hy
  have hc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ?_
    by_contra H
    have h1 : ¬ (mixedEmbedding.norm x ≤ ε ∨ 1 ≤ mixedEmbedding.norm x) := fun h => H (hz x h)
    push Not at h1
    refine hx (by simpa using p4 x (hε.trans h1.1).ne' h1.2.le fun h => H (by simp [f, h]))
  have key : ∀ t : ℝ, 0 < t → ∀ γ : 𝓞 K, γ ≠ 0 → IsTotallyPositive (γ : K) →
      HasSum (fun u : U => f (t⁻¹ • mixedEmbedding K ((u.1 : 𝓞 K) * γ : 𝓞 K)))
        (W (absNorm (span {γ}) / t ^ finrank ℚ K)) := fun t ht γ hγ pγ => by
    have hn : mixedEmbedding.norm (mixedEmbedding K γ) ≠ 0 := by
      rw [norm_mixedEmbedding_eq_absNorm]; simpa [absNorm_eq_zero_iff, -absNorm_span_singleton] using hγ
    have := (p2 _ hn).mul_left (W (absNorm (span {γ}) / t ^ finrank ℚ K))
    rw [mul_one] at this
    refine (congrArg (HasSum · _) (funext fun u => ?_)).mp this
    have e : mixedEmbedding K ((u.1 : 𝓞 K) * γ : 𝓞 K) = u.1 • mixedEmbedding K γ := by
      rw [unitSMul_smul, ← map_mul]; rfl
    have hp : ∀ w, 0 < (t⁻¹ • mixedEmbedding K ((u.1 : 𝓞 K) * γ : 𝓞 K)).1 w := fun w =>
      mul_pos (inv_pos.2 ht) (isTotallyPositive_iff.1
        (by simpa using ((hU' u.1).1 u.2).2.mul pγ) w)
    simp only [f]
    rw [ite_eq_left hp, e, mixedEmbedding.norm_smul, norm_unit_smul, norm_mixedEmbedding_eq_absNorm,
      p1 _ _ (inv_pos.2 ht).ne' (by rwa [norm_unit_smul]), abs_of_pos (inv_pos.2 ht), inv_pow,
      ← div_eq_inv_mul]
  refine ⟨U, f, hU', hf, hc, fun hW0 ⟨y, hy⟩ => ?_, fun x hx => ⟨?_, ?_⟩, key⟩
  · have hy0 : 0 < y := hε.trans (not_le.1 fun h => hy (h0 y (.inl h)))
    have := key (y⁻¹ ^ (finrank ℚ K : ℝ)⁻¹) (by positivity) 1 one_ne_zero
      (by simpa using isTotallyPositive_one)
    rw [Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne', span_singleton_one,
      absNorm_top, Nat.cast_one, one_div, inv_inv] at this
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra H
      push Not at H
      simp only [H] at this
      exact hy (this.unique hasSum_zero)
    refine hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun x => ?_) hx
    simp only [f, Pi.zero_apply]
    split_ifs
    exacts [mul_nonneg (hW0 _) (p0 _), le_rfl]
  · by_contra H
    exact hx (hz _ (.inl (not_le.1 H).le))
  · by_contra H
    exact hx (ite_eq_right H)

open scoped Classical in
private theorem tsum_lattice_eq {U : Subgroup (𝓞 K)ˣ}
    (hU : ∀ u : (𝓞 K)ˣ, u ∈ U ↔ (u : 𝓞 K) - 1 ∈ q ∧ IsTotallyPositive ((u : 𝓞 K) : K))
    {b c : Ideal (𝓞 K)} {α : 𝓞 K} (hc0 : c ≠ ⊥) (hc : IsCoprime c q) (hα : α ≠ 0) (h1 : α - 1 ∈ q)
    (pα : IsTotallyPositive (α : K)) (e : b * c = span {α}) (J : (Ideal (𝓞 K))⁰)
    (hJ : (J : Ideal (𝓞 K)) = c * q) {g : mixedSpace K → ℝ} {w : ℕ → ℝ}
    (hg : ∀ x, g x ≠ 0 → x ≠ 0 ∧ ∀ w, 0 < x.1 w)
    (hw : ∀ γ : 𝓞 K, γ ≠ 0 → IsTotallyPositive (γ : K) →
      HasSum (fun u : U => g (mixedEmbedding K ((u.1 : 𝓞 K) * γ : 𝓞 K))) (w (absNorm (span {γ}))))
    (hs : Summable fun v : idealLattice K (FractionalIdeal.mk0 K J) =>
      g (mixedEmbedding K α + v)) :
    HasSum (fun a => if RayEquiv q a b then w (absNorm a * absNorm c) else 0)
      (∑' v : idealLattice K (FractionalIdeal.mk0 K J), g (mixedEmbedding K α + v)) := by
  choose γ g0 g1 g2 g3 using fun a : {a // RayEquiv q a b} => (rayEquiv_iff hα h1 pα e).1 a.2
  have hmem (a : 𝓞 K) :
      mixedEmbedding K a ∈ idealLattice K (FractionalIdeal.mk0 K J) ↔ a ∈ c ∧ a ∈ q := by
    rw [mem_idealLattice, FractionalIdeal.coe_mk0, ← mem_inf, ← mul_eq_inf_of_isCoprime hc, ← hJ]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
      have : b = a := RingOfIntegers.coe_injective (mixedEmbedding_injective K h)
      exact this ▸ hb
    · exact fun h => ⟨a, ⟨a, h, rfl⟩, rfl⟩
  have hαc : α ∈ c := (span_singleton_le_iff_mem _).1 (e ▸ mul_le_right)
  have hsp (a) (u : (𝓞 K)ˣ) : span {(u : 𝓞 K) * γ a} = a.1 * c := by
    rw [span_singleton_mul_left_unit u.isUnit, g3]
  let i : {a // RayEquiv q a b} × U → idealLattice K (FractionalIdeal.mk0 K J) := fun p =>
    ⟨mixedEmbedding K ((p.2.1 : 𝓞 K) * γ p.1 - α : 𝓞 K), (hmem _).2
      ⟨c.sub_mem ((span_singleton_le_iff_mem _).1 (hsp _ _ ▸ mul_le_right)) hαc, by
        simpa using q.sub_mem (q.mul_sub_mul_mem ((hU _).1 p.2.2).1 (g1 p.1)) h1⟩⟩
  have hi' (p) : mixedEmbedding K α + i p = mixedEmbedding K ((p.2.1 : 𝓞 K) * γ p.1 : 𝓞 K) := by
    simp [i]
  have hi : Function.Injective i := by
    rintro ⟨a, u⟩ ⟨a', u'⟩ h
    have h2 : (u.1 : 𝓞 K) * γ a = u'.1 * γ a' := RingOfIntegers.coe_injective
      (mixedEmbedding_injective K (by rw [← hi' (a, u), h, hi']))
    obtain rfl : a = a' := Subtype.ext (mul_right_cancel₀ hc0 (by rw [← hsp a u, h2, hsp]))
    rw [Subtype.ext (Units.ext (mul_right_cancel₀ (g0 a) h2))]
  have hsupp : ∀ v ∉ Set.range i, g (mixedEmbedding K α + v) = 0 := by
    rintro ⟨v, hv⟩ hne
    by_contra H
    obtain ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩ := (mem_idealLattice K _).1 hv
    obtain ⟨d1, d2⟩ := (hmem δ).1 hv
    have e1 : mixedEmbedding K α + mixedEmbedding K (algebraMap (𝓞 K) K δ) =
        mixedEmbedding K (α + δ : 𝓞 K) := by simp
    obtain ⟨k1, k2⟩ := hg _ (e1 ▸ H)
    have k0 : α + δ ≠ 0 := fun h => k1 (by simp [h])
    have k3 := isTotallyPositive_iff.2 k2
    have k4 : α + δ - 1 ∈ q := by rw [add_sub_right_comm]; exact q.add_mem h1 d2
    obtain ⟨a, ha⟩ := dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 (c.add_mem hαc d1))
    have hab : RayEquiv q a b :=
      (rayEquiv_iff hα h1 pα e).2 ⟨_, k0, k4, k3, by rw [ha, mul_comm]⟩
    obtain ⟨u, hu⟩ : Associated (γ ⟨a, hab⟩) (α + δ) :=
      span_singleton_eq_span_singleton.1 (by rw [← g3, ha, mul_comm])
    have hu' : u ∈ U := by
      refine (hU u).2 ⟨?_, IsTotallyPositive.of_mul_left ?_ (g2 ⟨a, hab⟩)⟩
      · rw [← hu] at k4
        simpa [sub_mul] using q.sub_mem k4 (q.mul_mem_right (u : 𝓞 K) (g1 ⟨a, hab⟩))
      · rw [← hu] at k3; simpa using k3
    refine hne ⟨(⟨a, hab⟩, ⟨u, hu'⟩), Subtype.ext ?_⟩
    simp only [i]
    rw [mul_comm, hu, add_sub_cancel_left]
    rfl
  have H := (hi.hasSum_iff hsupp).2 hs.hasSum
  refine (hasSum_subtype_iff_indicator (s := {a | RayEquiv q a b})
    (f := fun a => w (absNorm a * absNorm c))).1 (H.prod_fiberwise fun a => ?_)
  simp only [Function.comp_apply, hi', ← map_mul absNorm]
  exact g3 a ▸ hw _ (g0 a) (g2 a)

open scoped Classical in
theorem exists_class_sum (hq : q ≠ ⊥) {W : ℝ → ℝ} (hW : ContDiff ℝ (finrank ℚ K + 1 : ℕ) W)
    (hW0 : ∀ y, 0 ≤ W y) {ε : ℝ} (hε : 0 < ε) (h0 : ∀ y, y ≤ ε ∨ 1 ≤ y → W y = 0)
    (hne : ∃ y, W y ≠ 0) : ∃ κ : ℝ, 0 < κ ∧ ∀ b : Ideal (𝓞 K), b ≠ ⊥ → IsCoprime b q →
      ∃ C : ℝ, ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ T : ℝ,
        HasSum (fun a => if RayEquiv q a b then W (absNorm a * y) else 0) T ∧ |T - κ / y| ≤ C := by
  obtain ⟨U, f, hU, hf, hfc, hI, hf0, hfs⟩ := exists_test_function hq hW hε h0
  replace hI := hI hW0 hne
  have hN {a : Ideal (𝓞 K)} (ha : a ≠ ⊥) : (1 : ℝ) ≤ absNorm a := by
    exact_mod_cast Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 ha)
  let V : ℝ := 2⁻¹ ^ InfinitePlace.nrComplexPlaces K * √|discr K|
  have hV : 0 < V := mul_pos (by positivity)
    (Real.sqrt_pos.2 (by exact_mod_cast abs_pos.2 (discr_ne_zero K)))
  have hq1 := hN hq
  refine ⟨(∫ x, f x) / (absNorm q * V), by positivity, fun b hb hbq => ?_⟩
  obtain ⟨c, α, hc0, hc, hα, h1, pα, e⟩ := exists_mul_eq_span_ray hq hb hbq
  let J : (Ideal (𝓞 K))⁰ := ⟨c * q, mem_nonZeroDivisors_iff_ne_zero.2 (mul_ne_zero hc0 hq)⟩
  obtain ⟨C, hC⟩ := exists_lattice_sum_le volume (idealLattice K (FractionalIdeal.mk0 K J))
    (f := fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp (by rwa [mixedEmbedding.finrank]))
    (hfc.comp_left (g := fun x : ℝ => (x : ℂ)) rfl)
  refine ⟨|C|, fun y hy0 hy1 => ?_⟩
  have hc1 := hN hc0
  set t : ℝ := (absNorm c / y) ^ (finrank ℚ K : ℝ)⁻¹
  have t1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hy0).2 (hy1.trans hc1)) (by positivity)
  have t0 : 0 < t := by linarith
  have tn : t ^ finrank ℚ K = absNorm c / y :=
    Real.rpow_inv_natCast_pow (by positivity) finrank_pos.ne'
  have H := tsum_lattice_eq hU hc0 hc hα h1 pα e J rfl (g := fun x => f (t⁻¹ • x))
    (w := fun n => W (n / t ^ finrank ℚ K)) (fun x hx => ?_) (hfs t t0) ?_
  · refine ⟨_, (congrArg (HasSum · _) (funext fun a => ?_)).mp H, ?_⟩
    · rw [tn]
      congr 2
      push_cast
      field_simp
    · have h2 := hC (mixedEmbedding K α) t t1
      rw [covolume_idealLattice, mixedEmbedding.finrank, integral_complex_ofReal,
        ← Complex.ofReal_tsum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, tn, FractionalIdeal.coe_mk0,
        FractionalIdeal.coeIdeal_absNorm, mul_assoc] at h2
      refine le_trans (le_of_eq ?_) (h2.trans ((div_le_div_of_nonneg_right (le_abs_self C)
        t0.le).trans (div_le_self (abs_nonneg C) t1)))
      congr 2
      simp only [J, map_mul, V]
      push_cast
      field_simp
  · obtain ⟨k1, k2⟩ := hf0 _ hx
    exact ⟨fun h => hε.not_ge (by simpa [h] using k1),
      fun w => (mul_pos_iff_of_pos_left (inv_pos.2 t0)).1 (k2 w)⟩
  · obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.exists_norm_le
    refine summable_of_hasFiniteSupport (((CocompactLattice.finite_inter_of_isBounded
      (L := (idealLattice K (FractionalIdeal.mk0 K J)).toAddSubgroup)
      (inferInstanceAs (DiscreteTopology (idealLattice K _)))
      (Metric.isBounded_closedBall (x := 0) (r := t * R + ‖mixedEmbedding K α‖))).preimage
        Subtype.val_injective.injOn).subset fun v hv => ⟨mem_closedBall_zero_iff.2 ?_, v.2⟩)
    have h2 := hR _ (subset_tsupport _ hv)
    rw [_root_.norm_smul, norm_inv, Real.norm_of_nonneg t0.le, ← div_eq_inv_mul, div_le_iff₀' t0] at h2
    have h3 := norm_sub_le (mixedEmbedding K α + v) (mixedEmbedding K α)
    rw [add_sub_cancel_left] at h3
    exact h3.trans (by linarith)

end Science.HeckeL
