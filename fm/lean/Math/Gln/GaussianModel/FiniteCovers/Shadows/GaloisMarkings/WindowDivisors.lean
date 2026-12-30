import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.Lattice
import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.Cells
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.VanishingDepth
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Limits

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : SlidingFunctions.Tower D Z) {z : Z} {U U' : Set Z}
  {V V' : L.Div} {B : ℝ}

theorem weight_eq {S} (m : MeasurableSet S) (e : order V =ᵐ[volume] S.indicator (order V')) : weight V = (weight V').restrict S := by
  rw [weight, weight, restrict_withDensity m, ← withDensity_indicator m]
  exact withDensity_congr_ae (e.mono fun v e => by by_cases h : v ∈ S <;> simp [e, h])

theorem resp_eq {S} (s : MeasurableSet S) (e : order V =ᵐ[volume] S.indicator (order V')) (m y) :
    resp V m y = ∫ v in S, response v (order V' v) m y ∂weight V' := by
  rw [resp, weight_eq s e]; exact setIntegral_congr_ae s (ae_weight.2 (e.mono fun v e _ h => by simp [e, h]))

theorem degree_eq₂ {S} (s : MeasurableSet S) (e : order V =ᵐ[volume] S.indicator (order V')) (p : 0 ≤ V) : ddeg V = (weight V').real S := by
  simp [← weight_univ p, weight_eq s e]

variable (D) in
def prime (v : L.Place) : Nat.Primes := Classical.epsilon (D.ord · v ≠ 0)

variable (D) in
def depth (ω : PrimePlace L) : ℝ := log ω.1 / ω.1 * D.ord ω.1 ω.2

@[fun_prop] theorem measurable_depth : Measurable (depth D) := by unfold depth; fun_prop

theorem depth_nonneg (ω) : 0 ≤ depth D ω := mul_nonneg (by positivity) (order_nonneg ..)

variable (D) in
theorem ae_depth : ∀ᵐ v, ∀ p ≠ prime D v, depth D (p, v) = 0 := (Motives.Values.ae_one_prime D).mono fun v h p n =>
  mul_eq_zero_of_right _ (by_contra fun k => n (h _ _ k (Classical.epsilon_spec (p := (D.ord · v ≠ 0)) ⟨p, k⟩)))

def offset (z : Z) (ω : PrimePlace L) : Z := T.θ ω * z⁻¹

@[fun_prop] theorem measurable_offset (z) : Measurable (offset T z) := by unfold offset; fun_prop

def near (z : Z) (B : ℝ) : Measure (PrimePlace L) := (weights D).restrict (offset T z ⁻¹' zone Z B)

theorem log_le {ω} (h : offset T z ω ∈ zone Z B) : log ω.1 ≤ B + Z.pos z := sub_le_iff_le_add.1 ((T.pos_θ_mul_inv z ω).ge.trans h.2.le)

instance : IsFiniteMeasure (near T z B) := isFiniteMeasure_restrict.2 (weights_ne_top fun _ => log_le T)

theorem restrict_near (m : MeasurableSet U) : (near T z B).restrict (offset T z ⁻¹' U) = (weights D).restrict (offset T z ⁻¹' (U ∩ zone Z B)) :=
  Measure.restrict_restrict (measurable_offset T z m)

theorem total_eq {κ : Z → ℝ} (s : ∀ ζ ∉ zone Z B, κ ζ = 0) (z) : T.total κ z = ∫ ω, κ (offset T z ω) ∂near T z B :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero (s := offset T z ⁻¹' zone Z B) (f := (κ <| offset T z ·)) fun ω => s (offset T z ω)).symm

theorem respond_eq {κ : Z → ℝ} (s : ∀ ζ ∉ zone Z B, κ ζ = 0) (m z y) :
    T.respond κ m (Z.pos z) z y = ∫ ω, κ (offset T z ω) * response ω.2 (depth D ω) (m (offset T z ω)) y ∂near T z B := by
  rw [near, setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h => by simp [s _ h]]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp [PrimeDivisors.thick, depth, offset, exp_neg, exp_log (Nat.cast_pos.2 ω.1.2.pos), div_eq_mul_inv]

theorem tendsto_near {f : Z → ℝ} (b : BddReal f) (c : ∀ᵐ ζ, ContinuousAt f ζ) (B) :
    Tendsto (fun z => ∫ ω, f (offset T z ω) ∂near T z B) (comap Z.pos atTop) (𝓝 (∫ ζ in zone Z B, f ζ)) := by
  have j := jordan_zone (Z := Z) B
  rw [← integral_indicator j.1]
  refine (SlidingFunctions.Averages.tendsto_total T ⟨b.indicator j.1, B, fun ζ h => (abs_lt.2 (mem_of_indicator_ne_zero h :)).le⟩ ?_).congr fun z =>
    integral_indicator (measurable_offset T z j.1) (f := (f <| offset T z ·))
  filter_upwards [c, j.2] with ζ c e
  by_cases h : ζ ∈ zone Z B
  exacts [c.congr (e.mono fun _ e => (indicator_of_mem (e.2 h) _).symm),
    continuousAt_const.congr (e.mono fun _ e => (indicator_of_notMem (mt e.1 h) _).symm)]

structure IsWindowDivisor (z : Z) (U : Set Z) (V : L.Div) : Prop where
  nonneg : 0 ≤ V
  eq : ∀ᵐ v, order V v = U.indicator 1 (offset T z (prime D v, v)) * depth D (prime D v, v)

theorem exists_isWindowDivisor (z) (m : MeasurableSet U) (l : U ⊆ zone Z B) : ∃ V, IsWindowDivisor T z U V := by
  choose V n e using fun p => (T.isPart p (m.preimage (measurable_mul_const z⁻¹))).exists_div
  have f : {p : Nat.Primes | log p ≤ B + Z.pos z}.Finite := ((finite_Iic ⌊exp (B + Z.pos z)⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset
    fun p h => Nat.le_floor (le_exp_of_log_le h)
  have q (p : Nat.Primes) : 0 ≤ log p / p := by positivity
  have n' (p) := smul_nonneg (q p) (n p)
  refine ⟨∑ p ∈ f.toFinset, (log p / p) • V p, Finset.sum_nonneg fun p _ => n' p, ?_⟩
  filter_upwards [GaussianFoundations.Probe.ae_order_sum f.toFinset n', ae_all_iff.2 e, ae_all_iff.2 fun p => order_smul (n p) (q p), ae_depth D] with v a b c d
  have e (p : Nat.Primes) : order ((log p / p) • V p) v = U.indicator 1 (offset T z (p, v)) * depth D (p, v) := by
    by_cases h : T.θ (p, v) * z⁻¹ ∈ U <;> simp [c, b, offset, depth, h]
  simp only [a, e]
  exact Finset.sum_eq_single _ (fun p _ n => by simp [d p n]) fun h => by rw [indicator_of_notMem fun k => h (by simpa using log_le T (l k)), zero_mul]

namespace IsWindowDivisor
variable {T} (h : IsWindowDivisor T z U V)
include h

theorem inf (k : IsWindowDivisor T z U' V') : IsWindowDivisor T z (U ∩ U') (V ⊓ V') := ⟨le_inf h.1 k.1, by
  filter_upwards [h.2, k.2, order_inf h.1 k.1] with v a b c
  by_cases i : offset T z (prime D v, v) ∈ U <;> by_cases j : offset T z (prime D v, v) ∈ U' <;> simp [a, b, c, i, j, depth_nonneg]⟩

theorem add (k : IsWindowDivisor T z U' V') (d : Disjoint U U') : IsWindowDivisor T z (U ∪ U') (V + V') := ⟨add_nonneg h.1 k.1, by
  filter_upwards [h.2, k.2, order_add h.1 k.1] with v a b c; rw [c, a, b, indicator_union_of_disjoint d, add_mul]⟩

theorem apart (k : IsWindowDivisor T z U' V') (d : Disjoint U U') : ∀ᵐ v, order V v = 0 ∨ order V' v = 0 := by
  filter_upwards [h.2, k.2] with v a b
  by_cases i : offset T z (prime D v, v) ∈ U
  · simp [b, d.notMem_of_mem_left i]
  · simp [a, i]

variable (m : MeasurableSet U)
include m

theorem map_eq : ((weights D).restrict (offset T z ⁻¹' U)).map Prod.snd = weight V := by
  ext A a
  have u := measurable_offset T z m
  have e (p : Nat.Primes) : .ofReal (log p / p) * placesOver D p {v | (p, v) ∈ Prod.snd ⁻¹' A ∩ offset T z ⁻¹' U} =
      ∫⁻ v in A, .ofReal (U.indicator 1 (offset T z (p, v)) * depth D (p, v)) := by
    have s : MeasurableSet {v | (p, v) ∈ Prod.snd ⁻¹' A ∩ offset T z ⁻¹' U} := measurable_prodMk_left ((measurable_snd a).inter u)
    rw [placesOver, withDensity_apply _ s, ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator s, ← lintegral_indicator a]
    refine lintegral_congr fun v => ?_
    by_cases i : v ∈ A <;> by_cases j : offset T z (p, v) ∈ U <;> simp [i, j, depth, ENNReal.ofReal_mul (by positivity : 0 ≤ log p / p)]
  rw [Measure.map_apply measurable_snd a, Measure.restrict_apply' u, weights_apply, weight, withDensity_apply _ a, tsum_congr e,
    ← lintegral_tsum fun p => by have := measurable_one.indicator (β := ℝ) m; fun_prop]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.2, ae_depth D] with v e d; rw [e]; exact tsum_eq_single _ fun p n => by simp [d p n]

theorem degree_eq₂ : ddeg V = (weights D).real (offset T z ⁻¹' U) := by
  simp [← weight_univ h.1, ← h.map_eq m, map_measureReal_apply measurable_snd]

theorem ddeg_eq_total_indicator : ddeg V = T.total (U.indicator 1) z := (h.degree_eq₂ m).trans (integral_indicator_one (measurable_offset T z m)).symm

theorem ddeg_le_of_subset_zone (l : U ⊆ zone Z B) : ddeg V ≤ 8 * |B| + 4 := by
  simpa [h.ddeg_eq_total_indicator m] using T.total_le (f := U.indicator 1) (B := 1) (fun ζ => by by_cases i : ζ ∈ U <;> simp [i]) (abs_nonneg B)
    (fun ζ n => (abs_lt.2 (l (mem_of_indicator_ne_zero n))).le.trans (le_abs_self _)) z

theorem resp_eq (x y) : resp V x y = ∫ ω in offset T z ⁻¹' U, response ω.2 (depth D ω) x y ∂weights D := by
  have := measurable_order V
  rw [resp, ← h.map_eq m, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  refine setIntegral_congr_ae (measurable_offset T z m) (ae_weights.2 fun p => ae_weight.2 ?_)
  filter_upwards [h.2, ae_depth D] with v e d q i
  obtain rfl : p = prime D v := by_contra fun n => (mul_pos (Integers.weight_pos p) q).ne' (d p n)
  simp [e, indicator_of_mem (mem_preimage.1 i)]

end IsWindowDivisor
end FiniteCoverTheory.Shadows.Principle
