import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.ConstantShift
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames

noncomputable section
namespace FiniteCoverTheory.Rigid.Persist
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open Integers (PrimePlace)
open scoped Matrix

variable {L : Lin} [World L] {ℓ N : ℕ} [Fact ℓ.Prime] [NeZero N] {R : Digits L ℓ} {Z : Flow} {ι : Type} (M : Frame Z) (c : Entropy.Leads R)
  {W : Loads Z ι} {μ : ι → ℕ} {κ : Z → ℝ} {a : Controls ℓ → UnitAddCircle} {ξ : ℕ → ℝ}

theorem d2_push_le {n : ℕ} {v : Controls ℓ → Fin M.D → ℤ} {e : Controls ℓ → Fin M.D → ℝ} {V K η τ : ℝ} {i ζ} (fa : Finitary a) (f : Finitary v)
    (b : ∀ u, ‖e u‖ ≤ V) (p : 0 ≤ K) (near : ∀ u l, |v u l - ℓ ^ n * e u l| ≤ K) (d : ∀ u, dist (M.val (e u) ζ : UnitAddCircle) (a u) ≤ η)
    (small : M.D * (2 * (V + (K + 1)) + ℓ ^ N * (μ i * ‖M.row ζ‖) * K) / ℓ ^ n ≤ τ) :
    d2 (R.gate (push M.D n fun x => v (x ∘ .inr)) • M.marks c μ N n 0 i ζ) (M.marks c μ N n (fun i _ u => μ i • a u) i ζ) ≤
      perturbationRadius c (τ + ℓ ^ N * μ i * η) := by
  have one : (1 : ℝ) ≤ ℓ ^ n := one_le_pow₀ (one_le_two.trans two_le_base)
  have := (_root_.norm_nonneg _).trans (b 0); have := dist_nonneg.trans (d 0)
  refine d2_push c (B := ⌈ℓ ^ n * V + K⌉₊) _ (off_box f) (fun x l => ?_) (.const 0) (.const 0) (M.plain (isShift_const fa μ) n (μ i) i ζ) ?_ fun x => ?_
  · have u := abs_le.1 (near (x ∘ .inr) l); have w := abs_le.1 ((norm_le_pi_norm _ l).trans (b (x ∘ .inr)))
    have : |(v (x ∘ .inr) l : ℝ)| ≤ ℓ ^ n * V + K := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    exact_mod_cast this.trans (Nat.le_ceil _)
  · calc _ ≤ M.D * (2 * (ℓ ^ n * (V + (K + 1))) / (ℓ : ℝ) ^ (2 * n)) := by gcongr; nlinarith [Nat.ceil_lt_add_one (a := ℓ ^ n * V + K) (by positivity)]
      _ = M.D * (2 * (V + (K + 1)) + 0) / ℓ ^ n := by rw [pow_mul']; field_simp; ring
      _ ≤ _ := le_add_of_le_of_nonneg (le_trans (by gcongr; positivity) small) (by positivity)
  set u := x ∘ Sum.inr
  have k : |M.row ζ ⬝ᵥ (fun l => v u l / (ℓ : ℝ) ^ n) - M.val (e u) ζ| ≤ M.D * ‖M.row ζ‖ * (K / ℓ ^ n) := by
    rw [Frame.val, ← dotProduct_sub]; refine (abs_dot_le ..).trans ?_
    gcongr; refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
    rw [Pi.sub_apply, div_sub' (by positivity), norm_div, Real.norm_of_nonneg (zero_le_one.trans one)]; gcongr; exact near u l
  simp only [Pi.zero_apply]
  rw [_root_.add_zero, dotProduct_add, AddCircle.coe_add, Frame.read, dist_add_left, smul_dotProduct, Nat.cast_smul_eq_nsmul, AddCircle.coe_nsmul,
    dist_eq_norm, ← nsmul_sub]
  grw [norm_nsmul_le, ← dist_eq_norm, dist_triangle _ (M.val (e u) ζ : UnitAddCircle), d, dist_coe_le, k, ← small]
  calc _ = M.D * (0 + ℓ ^ N * (μ i * ‖M.row ζ‖) * K) / ℓ ^ n + ℓ ^ N * μ i * η := by ring
    _ ≤ _ := by gcongr; positivity

theorem exists_growth (r : Tendsto ξ atTop atTop) (C : ℝ) :
    ∃ G, ∀ᶠ j in atTop, ∀ z y, |Z.pos z - ξ j| ≤ 1 → ‖y‖ ≤ exp (C * ξ j) → ‖M.ρ z *ᵥ y‖ ≤ exp (G * ξ j) := by
  obtain ⟨_, _, _, F, f, l, -⟩ := M.exists_linear
  refine ⟨1 + 2 * |M.β| + C, ?_⟩
  filter_upwards [r.eventually_ge_atTop 1, (tendsto_exp_atTop.comp r).eventually_ge_atTop (M.D * F)] with j one w z y m b
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (abs_dot_le ..).trans ?_
  calc _ ≤ M.D * (F * exp (|M.β| * (2 * ξ j))) * exp (C * ξ j) := by
        gcongr; refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (l ..).trans ?_
        gcongr _ * exp ?_; refine (le_abs_self _).trans ?_; rw [abs_mul]; gcongr; clear * - m one; grind
    _ ≤ exp (ξ j) * exp (|M.β| * (2 * ξ j)) * exp (C * ξ j) := by rw [← mul_assoc]; gcongr ?_ * _ * _; exact w
    _ = _ := by simp only [← exp_add]; congr 1; ring

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z)

theorem total_le_add {f : Z → ℝ} {E : Set (PrimePlace L)} {F G : ℝ} {z} (k : Confined κ) (p : ∀ ζ, 0 ≤ κ ζ) (q : ∀ ζ, 0 ≤ f ζ) (g : 0 ≤ G)
    (b : ∀ ζ, κ ζ * f ζ ≤ F) (e : weights D E ≠ ⊤) (l : ∀ ω ∉ E, κ (T.θ ω * z⁻¹) ≠ 0 → f (T.θ ω * z⁻¹) ≤ G) :
    T.total (fun ζ => κ ζ * f ζ) z ≤ T.total κ z * G + (weights D).real E * F := by
  have u := measurableSet_toMeasurable (weights D) E
  have i := (integrable_indicator_iff u).2 (integrableOn_const (C := F) (measure_toMeasurable E ▸ e))
  have w := (T.integrable_total k z).mul_const G
  refine (integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (p _) (q _)) (w.add i) (.of_forall fun ω => ?_)).trans_eq ?_
  · by_cases h : ω ∈ toMeasurable (weights D) E
    · simpa [h] using le_add_of_nonneg_of_le (mul_nonneg (p _) g) (b _)
    by_cases n : κ (T.θ ω * z⁻¹) = 0
    · simp [h, n]
    · simpa [h] using mul_le_mul_of_nonneg_left (l ω (fun m => h (subset_toMeasurable _ _ m)) n) (p _)
  · rw [integral_add' w i, integral_mul_const, integral_indicator_const _ u, Measure.real, measure_toMeasurable]; rfl

theorem eventually_push {n : ℕ → ℕ} {y : ℕ → Controls ℓ → Fin M.D → ℝ} {Q : ℕ → PrimePlace L → Prop} {B C η ε : ℝ} (K : ℕ) (s : Separate W μ κ)
    (k : Continuous κ) (sup : ∀ ζ, κ ζ ≠ 0 → |Z.pos ζ| ≤ B) (r : Tendsto ξ atTop atTop)
    (high : ∀ G, Tendsto (fun j => exp (G * ξ j) / (ℓ : ℝ) ^ n j) atTop (𝓝 0)) (fa : Finitary a) (b : ∀ᶠ j in atTop, ∀ u, ‖y j u‖ ≤ exp (C * ξ j))
    (rare : Rarely D ξ (B + 1) fun j ω => Q j ω ∧ ∃ u, η < dist (M.val (y j u) (T.θ ω) : UnitAddCircle) (a u)) (p : 0 < ε)
    (small : ∑ i ∈ W.index, perturbationRadius c (ℓ ^ N * μ i * η) ≤ ε) :
    ∀ᶠ j in atTop, ∀ z, |Z.pos z - ξ j| ≤ 1 → (∀ ω, κ (T.θ ω * z⁻¹) ≠ 0 → Q j ω) → ∀ v : Controls ℓ → Fin M.D → ℤ, Finitary v →
      (∀ u l, |v u l - ℓ ^ n j * (M.ρ z *ᵥ y j u) l| ≤ K) → d2 (R.gate (push M.D (n j) fun x => v (x ∘ .inr)) • T.mixed W (M.marks c μ N (n j) 0) 0 z)
        (T.mixed W (M.marks c μ N (n j) fun i _ u => μ i • a u) 0 z) ≤ 5 * ε := by
  obtain ⟨G, grow⟩ := exists_growth M r C
  obtain ⟨A, _, row⟩ := M.exists_row_le W μ
  obtain ⟨F, top⟩ := s.confined.bounded
  let τ j := M.D * (2 * (exp (G * ξ j) + (K + 1)) + ℓ ^ N * A * K) / ℓ ^ n j
  have t : Tendsto τ atTop (𝓝 0) := by
    convert ((high G).const_mul (M.D * 2 : ℝ)).add ((high 0).const_mul (M.D * (2 * (K + 1) + ℓ ^ N * A * K))) using 2 <;> simp [τ]; ring
  filter_upwards [grow, b, ((Continuous.tendsto (f := fun x => ∑ i ∈ W.index, perturbationRadius c (x + ℓ ^ N * μ i * η)) (by fun_prop) 0).comp t).eventually_le_const
      (u := 2 * ε) (by simp only [_root_.zero_add]; linarith),
    (((ENNReal.tendsto_toReal (by simp)).comp rare).mul_const (F * (W.index.card • (1 + 1)))).eventually_le_const (u := ε) (by simpa),
    (tendsto_atTop_add_const_right _ (-1) r).eventually (eventually_forall_ge_atTop.2 (eventually_comap.1
      ((T.tendsto_total s.confined (.of_forall fun _ => k.continuousAt)).eventually_le_const (u := 2) (by simp [s.load]))))]
    with j grow b sum bad two z pos good v f near
  have m {δ} (h : IsShift δ) := M.bddFlags_marks (N := N) (n := n j) c μ h
  set γ := R.gate (push M.D (n j) fun x => v (x ∘ .inr))
  have m₁ i := (m .zero i).aut γ; have m₂ := m (isShift_const fa μ)
  let g := gap W (γ • M.marks c μ N (n j) 0 · ·) (M.marks c μ N (n j) fun i _ u => μ i • a u)
  have g₀ ζ : 0 ≤ g ζ := Finset.sum_nonneg fun _ _ => d2_nonneg ..
  have g₁ ζ : g ζ ≤ W.index.card • (1 + 1) := Finset.sum_le_card_nsmul _ _ _ fun i _ => (d2_triangle _ 0 _).trans (by
    rw [d2_zero, d2_comm, d2_zero, norm_aut]; exact add_le_add (M.norm_marks_le ..) (M.norm_marks_le ..))
  rw [← T.mixed_aut W (m .zero)]
  refine (T.d2_mixed_le W m₁ 0 z m₂).trans ((s.weigh_le (f := g) T m₁ m₂ ⟨Finset.measurable_sum _ fun i _ => ((m₁ i).d2 (m₂ i)).1, _,
    fun ζ => (abs_of_nonneg (g₀ ζ)).trans_le (g₁ ζ)⟩ (fun _ _ => le_rfl) z).trans ?_)
  refine (total_le_add (G := 2 * ε) (E := {ω | |log ω.1 - ξ j| ≤ B + 1 ∧ Q j ω ∧ ∃ u, η < dist (M.val (y j u) (T.θ ω) : UnitAddCircle) (a u)})
    T s.confined s.nonneg g₀ (by positivity) (fun ζ => mul_le_mul (le_of_abs_le (top ζ)) (g₁ ζ) (g₀ ζ) ((abs_nonneg _).trans (top ζ)))
    (weights_ne_top fun _ h => sub_le_iff_le_add.1 (le_of_abs_le h.1)) fun ω h e => le_trans (Finset.sum_le_sum fun i l => ?_) sum).trans ?_
  · refine d2_push_le M c fa f (fun u => grow z _ pos (b u)) K.cast_nonneg near (fun u => not_lt.1 fun w => h ⟨?_, good ω e, u, ?_⟩) ?_
    · exact (abs_sub_le _ (Z.pos z) _).trans (add_le_add (T.pos_θ_mul_inv z ω ▸ sup _ e) pos)
    · simpa only [M.val_mulVec, inv_mul_cancel_right] using w
    · grw [row i l _ (s.κ_eq i ▸ e)]
  · exact (add_le_add (mul_le_mul_of_nonneg_right (two _ (by linarith [neg_le_of_abs_le pos]) z rfl) (by positivity)) bad).trans_eq (by ring)

end FiniteCoverTheory.Rigid.Persist
