import Mathlib

noncomputable section
namespace ArtinSoluble.C.Zeta.HeckeSeries₂
open Filter Topology NumberField
variable {ι : Type}

open Classical in
theorem hasSum_finset {𝕜 : Type} [RCLike 𝕜] (g : ι → ℤ → 𝕜) (a : ι → 𝕜) (h : ∀ i, HasSum (g i) (a i)) (s : Finset ι) :
    HasSum (fun D : ι →₀ ℤ => if ∀ i ∉ s, D i = 0 then ∏ i ∈ s, g i (D i) else 0) (∏ i ∈ s, a i) := by
  induction s using Finset.induction with
  | empty =>
    refine (hasSum_ite_eq (0 : ι →₀ ℤ) (1 : 𝕜)).congr_fun fun D => ?_
    simp [Finsupp.ext_iff]
  | insert j s hj ih =>
    have inj : Function.Injective fun D : ι →₀ ℤ => (D j, D.erase j) := fun D E e => by
      obtain ⟨a, b⟩ := Prod.mk.inj e
      rw [← D.single_add_erase j, a, b, E.single_add_erase]
    have m := summable_mul_of_summable_norm (h j).summable.norm ih.summable.norm
    have := (h j).mul ih m
    rw [Finset.prod_insert hj]
    refine ((inj.hasSum_iff ?_).2 this).congr_fun fun D => ?_
    · rintro ⟨n, D⟩ k
      rw [if_neg, mul_zero]
      exact fun z => k ⟨D.update j n, by simp [show D j = 0 from z j hj]⟩
    · simp only [Function.comp, mul_ite, mul_zero]
      refine if_congr (forall_congr' fun i => by by_cases i = j <;> simp [*]) ?_ rfl
      rw [Finset.prod_insert hj]
      exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [Finsupp.erase_ne (by rintro rfl; exact hj hi)])

theorem euler (g : ι → ℤ → ℂ) (h : ∀ i, Summable (g i)) (T : Finset ι) (one : ∀ i ∉ T, g i 0 = 1)
    (m : Multipliable fun i => ∑' n, ‖g i n‖) :
    ∃ L, HasSum (fun D : ι →₀ ℤ => ∏ᶠ i, g i (D i)) L ∧ HasProd (fun i => ∑' n, g i n) L := by
  classical
  have e (D : ι →₀ ℤ) (s : Finset ι) (le : T ≤ s) (z : ∀ i ∉ s, D i = 0) : ∏ᶠ i, g i (D i) = ∏ i ∈ s, g i (D i) :=
    finprod_eq_prod_of_mulSupport_subset _ fun i k => by_contra fun n => k (by simp only [z i n, one i fun t => n (le t)])
  have ev (D : ι →₀ ℤ) : ∀ᶠ s : Finset ι in atTop, ∀ i ∉ s, D i = 0 :=
    (eventually_ge_atTop D.support).mono fun s le i n => Finsupp.notMem_support_iff.1 fun t => n (le t)
  have sum : Summable fun D : ι →₀ ℤ => ‖∏ᶠ i, g i (D i)‖ := by
    obtain ⟨c, hc⟩ := m
    refine summable_of_sum_le (c := c) (fun _ => norm_nonneg _) fun u => ge_of_tendsto (x := atTop) hc ?_
    filter_upwards [eventually_ge_atTop T, u.eventually_all.2 fun D _ => ev D] with s le z
    refine le_trans (Finset.sum_le_sum fun D hD => ?_)
      (sum_le_hasSum u (fun D _ => by positivity) (hasSum_finset _ _ (fun i => (h i).norm.hasSum) s))
    rw [if_pos (z D hD), e D s le (z D hD), norm_prod]
  refine ⟨_, sum.of_norm.hasSum, ?_⟩
  refine Tendsto.congr (l₁ := atTop) (fun s => (hasSum_finset g _ (fun i => (h i).hasSum) s).tsum_eq)
    (tendsto_tsum_of_dominated_convergence sum (fun D => tendsto_const_nhds.congr' ?_) ?_)
  · filter_upwards [eventually_ge_atTop T, ev D] with s le z
    rw [if_pos z, e D s le z]
  · filter_upwards [eventually_ge_atTop T] with s le D
    split_ifs with z
    · rw [e D s le z]
    · simp

theorem summable_ideal (K : Type) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    Summable fun I : Ideal (𝓞 K) => ((I.absNorm : ℝ) ^ s)⁻¹ := by
  have L : LSeriesSummable (fun n => Nat.card {I : Ideal (𝓞 K) // I.absNorm = n}) s := by
    have := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
      (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))
    obtain ⟨x, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hs)).exists
    refine LSeriesSummable.of_re_le_re (s := x) (by simpa using h2.2.le) ?_
    by_contra h
    exact h1 (by rw [dedekindZeta, LSeries.eq_zero_of_not_LSeriesSummable _ _ h, mul_zero])
  have (n : ℕ) : Finite {I : Ideal (𝓞 K) // I.absNorm = n} := Ideal.finite_setOfPred_absNorm_eq n
  rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => I.absNorm).summable_iff,
    summable_sigma_of_nonneg fun _ => by dsimp; positivity]
  refine ⟨fun _ => .of_finite, L.norm.congr fun n => ?_⟩
  rw [tsum_congr (g := fun _ => ((n : ℝ) ^ s)⁻¹) fun I => by simp [I.2], tsum_const, LSeries.norm_term_eq]
  split_ifs with h
  · simp [h, Real.zero_rpow (zero_lt_one.trans hs).ne']
  · simp [div_eq_mul_inv]

end ArtinSoluble.C.Zeta.HeckeSeries₂
