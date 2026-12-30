import Gln.GaussianModel.FiniteCovers.Shadows.GaloisMarkings.WindowConvergence
import Gln.GaussianModel.FiniteCovers.Averages.MixedMarkingLaws

noncomputable section
namespace FiniteCoverTheory.Shadows.Principle
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Set
open scoped ENNReal

theorem le_at_zero {f : ℝ → ℝ} {a : ℝ} (c : Continuous f) (h : ∀ ε > 0, a ≤ f ε) : a ≤ f 0 :=
  ge_of_tendsto (c.continuousWithinAt (s := Ioi 0)) (eventually_nhdsWithin_of_forall h)

variable {L L₁ L₂ : Lin} [World L] [World L₁] [World L₂] {𝒰 : Ultrafilter ℕ} {Γ : Passage L L₁ L₂ 𝒰} {y : ℕ → L.SubspaceFlag} {A : L₂.SubspaceFlag} {Z : Flow} {ι : Type}
  {W W' : Loads Z ι} {m : ι → Z → L.SubspaceFlag} {B C : ℝ}

theorem momentLE_zero (C) : (0 : L.SubspaceFlag).MomentLE C := by
  have s : (0 : L.SubspaceFlag).LawSupportedIn (Icc 0 0) := lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.zero_apply], fun t p => by simp [Flag.zero_apply, not_le.2 p]⟩
  exact (lintegral_congr_ae (g := fun _ => 0) (Eventually.mono s fun x h => by simp [h.2.antisymm h.1])).trans_le (by simp)

theorem norm_mark_le (h : ConstantMarks C m) (p : 0 ≤ C) (i ζ) : ‖m i ζ‖ ≤ √(C + 1) :=
  Real.le_sqrt_of_sq_le (by simpa [p] using SlidingFunctions.Averages.sq_norm_le (h.moment i ζ))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} {z : ℕ → Z}

theorem sqrt_remoteBandCoherence_loads [Values T] (h : ConstantMarks C m) (i : W'.index = W.index) (p : W'.price = W.price) :
    √(T.remoteBandCoherence W m) ≤ √(T.remoteBandCoherence W' m) + ∑ i ∈ W.index, ∫ ζ, |W.κ i ζ - W'.κ i ζ| * ‖m i ζ‖ := by
  classical
  let f (i ζ) := |W.κ i ζ - W'.κ i ζ| * ‖m i ζ‖
  have c (i) : Confined (f i) := ((W.confined i).sub (W'.confined i)).abs.mul (h.bddFlags i).norm
  have := le_at_zero (a := 0) (f := fun ε => √(T.remoteBandCoherence W' m + 3 * ε) + (∑ i ∈ W.index, ∫ ζ, f i ζ) + 3 * ε - √(T.remoteBandCoherence W m - 3 * ε)) (by fun_prop) ?_
  · simpa using this
  intro ε e
  obtain ⟨ξ, a, b, d⟩ := ((T.mean_remoteBandCoherence W h ε e).and ((T.mean_remoteBandCoherence W' h ε e).and
    ((tendsto_finsetSum W.index fun i _ => SlidingFunctions.Averages.tendsto_mean_total T (c i)).eventually_le_const (u := ε) (by simpa)))).exists
  have u (W : Loads Z ι) : BddReal fun z => |‖T.mixed W m 0 z‖ ^ 2 - T.remoteBandCoherence W m| :=
    (((T.bddFlags_mixed W h.bddFlags measurable_const measurable_id).norm.pow 2).sub (.const _)).abs
  have v (i) : BddReal fun z => |T.total (f i) z - ∫ ζ, f i ζ| := ((T.bddReal_total (c i) measurable_id).sub (.const _)).abs
  have w := FiniteCoverTheory.Averages.bddReal_sum (s := W.index) v
  obtain ⟨z, l⟩ := exists_le_integral (μ := volume.restrict (unitBand Z ξ)) (((u W).add (u W')).add w).integrable
  rw [integral_add ((u W).add (u W')).integrable w.integrable, integral_add (u W).integrable (u W').integrable,
    integral_finsetSum _ fun i _ => (v i).integrable] at l
  grw [a 0, b 0, d, ← Finset.abs_sum_le_sum_abs, Finset.sum_sub_distrib] at l
  have k : d2 (T.mixed W m 0 z) (T.mixed W' m 0 z) ≤ ∑ i ∈ W.index, T.total (f i) z :=
    (T.d2_mixed_loads W h.bddFlags 0 z W' i.le p).trans_eq (Finset.sum_congr rfl fun _ k => by simp [i, k, f])
  have : √(T.remoteBandCoherence W m - 3 * ε) ≤ ‖T.mixed W m 0 z‖ := Real.sqrt_le_iff.2 ⟨Flag.norm_nonneg _, by clear * - l; grind⟩
  have : ‖T.mixed W' m 0 z‖ ≤ √(T.remoteBandCoherence W' m + 3 * ε) := Real.le_sqrt_of_sq_le (by clear * - l; grind)
  have : ∑ i ∈ W.index, T.total (f i) z ≤ (∑ i ∈ W.index, ∫ ζ, f i ζ) + 3 * ε := by clear * - l; grind
  linarith [le_of_abs_le (Flag.abs_norm_sub_le (T.mixed W m 0 z) (T.mixed W' m 0 z))]

def datum (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag) (ζ : Z) (i : W.index) := (W.κ i ζ, Sq.mk (m i ζ))

theorem abs_respond_cells {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν] {ζ : Ω → Z} {v : Ω → L.Place} {o d : Ω → ℝ} {t : ℕ}
    {k : Z → Fin t} (x : Fin t → Z) {N} (mζ : Measurable ζ) (mv : Measurable v) (mo : Measurable o) (mk : Measurable k) (h : ∀ i, BddFlags (m i))
    (n : ∀ i ζ, ‖m i ζ‖ ≤ N) (b : BddReal d) (l : ∀ ω i, dist (datum W m (ζ ω) i) (datum W m (x (k (ζ ω))) i) ≤ d ω) (y : L.SubspaceFlag) :
    |∑ i ∈ W.index, ∫ ω, W.κ i (ζ ω) * response (v ω) (o ω) (m i (ζ ω)) y ∂ν -
      ∑ l, ∑ i ∈ W.index, W.κ i (x l) * ∫ ω in ζ ⁻¹' (k ⁻¹' {l}), response (v ω) (o ω) (m i (x l)) y ∂ν| ≤
        W.index.card * (N + W.price) * ‖y‖ * ∫ ω, d ω ∂ν := by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ ((N + W.price) * ‖y‖ * ∫ ω, d ω ∂ν) fun i j => ?_).trans_eq (by ring))
  have := h i; have := (m i 1).norm_nonneg.trans (n i 1); have := W.price_pos; have := y.norm_nonneg
  simp only [← integral_const_mul (W.κ ..)]
  exact abs_cells_le (F := fun l ω => W.κ i (x l) * response (v ω) (o ω) (m i (x l)) y) (mk.comp mζ) (fun _ => by fun_prop)
    (((W.bddReal i).comp mζ).mul (by fun_prop)) b fun ω =>
      (abs_mul_response_sub_le (n ..) ((abs_of_nonneg (W.nonneg ..)).trans_le (W.κ_le j _)) le_rfl ..).trans (mul_le_mul_of_nonneg_left (l ω ⟨i, j⟩) (by positivity))

variable [Sheaves L₂] [Places L₂] {P : Probe L₂ Z}

variable (Γ P W m A) in
def Passage.net : ℝ := 2 * (∑ i ∈ W.index, Γ.respond P (W.κ i) (m i) A - W.price * A.height.toReal) - ‖A‖ ^ 2

variable (W m B C) in
structure IsGalois : Prop extends ConstantMarks C m where
  nonneg : 0 ≤ C
  continuous : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (m i ζ)) ζ
  continuous_κ : ∀ i ∈ W.index, ∀ᵐ ζ, ContinuousAt (W.κ i) ζ
  support : ∀ i ∈ W.index, ∀ ζ ∉ zone Z B, W.κ i ζ = 0

namespace Follows
variable (F : Follows Γ T z B P) (g : IsGalois W m B C)
include F g

theorem le_net (t : Γ.Tends y A) (f : ∀ n, (y n).height ≠ ∞) :
    Below 𝒰 (fun n => 2 * T.gain W m (Z.pos (z n)) (z n) (y n) - ‖y n‖ ^ 2) (Γ.net A W m P) :=
  ((((Below.sum fun i j => F.respond_le t (W.bddReal i) (g.bddFlags i) (g.continuous_κ i j) (g.continuous i j) (g.support i j)).add
    ((t.below f).mul W.price_pos)).mul two_pos).add (.of_tendsto (t.norm.pow 2).neg)).mono (fun n => by simp [Frobenius.gain, sub_eq_add_neg])
      (by simp [Passage.net, sub_eq_add_neg])

variable [Values T]

theorem tendsto_remoteBandCoherence : Tendsto (fun n => ‖T.mixed W m (Z.pos (z n)) (z n)‖ ^ 2) 𝒰 (𝓝 (T.remoteBandCoherence W m)) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p =>
    (F.far.eventually (T.near_remoteBandCoherence W g.1 (fun i j => (g.continuous_κ i j).and (g.continuous i j)) ε p)).mono fun _ h => h _

theorem net_le (f : A.height ≠ ∞) : Γ.net A W m P ≤ T.remoteBandCoherence W m := by
  have r := W.price_pos; have a₀ := A.norm_nonneg; have o := (jordan_zone (Z := Z) B).1
  let N := √(C + 1); let K := W.index.card * (N + W.price)
  have k₀ : 0 ≤ K := by positivity
  refine (le_at_zero (f := fun ε => (√(T.remoteBandCoherence W m + ε) + K * ε) ^ 2 + (W.price * (2 * N)) ^ 2 * ε * P.μ.real univ + 2 * (K * ‖A‖ * ε))
    (by fun_prop) fun ε e => ?_).trans_eq (by simp [T.remoteBandCoherence_nonneg W g.1])
  obtain ⟨t, x, k, mk, j, small, bd, i, i'⟩ := F.exists_cells (f := datum W m) (.pi fun i =>
    (Riemann.of_real (W.bddReal i) (g.continuous_κ i i.2)).prod (.of_flags (g.bddFlags i) (g.continuous i i.2))) e
  choose V p w using fun l => Γ.exists_isWindowDivisor_term T z B fun _ => (j l).1
  have ord (l) := F.order_eq (j l) (w l); have u (l) := P.measurable (j l).1
  have a : Apart fun l => Γ.e.div (V l) := ⟨fun l => Γ.e.div_nonneg (p l), fun l l' n => by
    filter_upwards [ord l, ord l'] with v a b; by_cases h : k (P.ζ v) = l <;> simp [a, b, h, n]⟩
  let ϖ (l) (i : Option W.index) := i.elim (1 - ∑ i ∈ W.index, W.κ i (x l) / W.price) (W.κ · (x l) / W.price)
  let M (l) (i : Option W.index) := i.elim 0 (m · (x l))
  have mix (l) (G : L.SubspaceFlag → ℝ) (z : G 0 = 0) : ∑ i, ϖ l i * (W.price * G (M l i)) = ∑ i ∈ W.index, W.κ i (x l) * G (m i (x l)) := by
    rw [← W.index.sum_coe_sort]; simp [ϖ, M, z, ← mul_assoc, r.ne']
  have main := Γ.net_le_mixed p a (fun n => ⟨fun l => (w l n).1, fun l l' ne => (w l n).apart (w l' n)
      ((pairwise_disjoint_fiber k ne).mono inter_subset_left inter_subset_left)⟩) (m := M) (ϖ := ϖ) (c := √(T.remoteBandCoherence W m + ε) + K * ε) r
    (fun l i => i.rec (by simpa [ϖ, ← Finset.sum_div, div_le_one r] using W.leStrengthBoundPrice (x l)) fun i => div_nonneg (W.nonneg ..) r.le)
    (fun l => by simp [ϖ, W.index.sum_attach (W.κ · (x l) / W.price)])
    (fun l i => i.rec (momentLE_zero C) fun i => g.moment ..) g.nonneg (by positivity)
    (fun n l => (w l n).ddeg_le_of_subset_zone ((j l).1.inter o) inter_subset_right) f ?_
  · have h := abs_respond_cells (W := W) (m := fun i ζ => Γ.up (m i ζ)) P.μ x P.measurable measurable_id' (measurable_order P.J) mk
      (fun i => Γ.bddFlags_up (g.bddFlags i)) (N := N) (by simpa using norm_mark_le g.1 g.nonneg) (bd.comp P.measurable)
      (fun v i => le_trans congr(max _ $(Γ.d2_up ..)).le (dist_le_pi_dist (datum W m (P.ζ v)) (datum W m (x (k (P.ζ v)))) i)) A
    have s : ∑ l, (W.price * (ddeg (Γ.e.div (V l)) * (2 * N))) ^ 2 ≤ (W.price * (2 * N)) ^ 2 * ε * P.μ.real univ := by
      have := sum_cells (ν := P.μ) (mk.comp P.measurable) (.const 1)
      simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, preimage_comp] at this
      rw [← this, Finset.mul_sum]; refine Finset.sum_le_sum fun l _ => ?_
      grw [degree_eq₂ (u l) (ord l) (a.1 l), ← small l]; linarith
    simp only [fun l => mix l (fun m => resp (Γ.e.div (V l)) (Γ.up m) A) (by simp [resp])] at main
    simp only [resp_eq (u _) (ord _)] at main
    grw [i] at h; simp only [Passage.net, Passage.respond]; linarith [le_of_abs_le h]
  filter_upwards [i', (F.tendsto_remoteBandCoherence g).eventually_le_const (lt_add_of_pos_right _ e)] with n i b y f
  have := y.norm_nonneg
  have h := abs_respond_cells (W := W) (near T (z n) B) x (measurable_offset T (z n)) measurable_snd (measurable_depth (D := D)) mk g.bddFlags
    (norm_mark_le g.1 g.nonneg) (bd.comp (measurable_offset T (z n))) (fun ω => dist_le_pi_dist _ _) y
  have l := ((T.isAverage W g.bddFlags (Z.pos (z n)) (z n)).le f).trans (le_of_abs_le (abs_pair_le ..))
  grw [Real.le_sqrt_of_sq_le b, Frobenius.gain, Finset.sum_congr rfl fun i j => respond_eq T (g.support i j) .., sub_self, Real.exp_zero, div_one] at l
  simp only [fun l => mix l (resp (Γ.Λ.term n (V l)) · y) (by simp [resp])]
  simp only [restrict_near T (j _).1, ← (w _ n).resp_eq ((j _).1.inter o)] at h
  grw [i] at h; linarith [neg_le_of_abs_le h]

end Follows
end FiniteCoverTheory.Shadows.Principle
