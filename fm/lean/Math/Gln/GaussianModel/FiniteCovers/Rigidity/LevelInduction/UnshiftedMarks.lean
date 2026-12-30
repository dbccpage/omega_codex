import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.Laws
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.NullVectors
import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real
open SlidingFunctions.Box (mean_le)

namespace Ladder

theorem le_of_test {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f g : Ω → ℝ} {S : Set Ω} {a b e x v : ℝ} (hf : BddReal f)
    (hg : BddReal g) (p : 0 < v) (q : 0 ≤ x) (i : ∫ z, |f z - a| ∂ν ≤ x * v) (j : ∫ z, |g z - b| ∂ν ≤ x * v) (m : MeasurableSet S) (s : v ≤ ν.real S)
    (l : ∀ z ∈ S, g z ≤ f z + e) : b ≤ a + e + 2 * x := by
  have k : Integrable (fun z => |f z - a| + |g z - b|) ν := BddReal.integrable (by fun_prop)
  have := (setIntegral_ge_of_const_le_real (c := b - a - e) m (measure_ne_top ν S) (fun z h => by have := l z h; grind) k.integrableOn).trans
    (setIntegral_le_integral k (.of_forall fun _ => by positivity))
  rw [Box.mean_add (by fun_prop) (by fun_prop)] at this
  by_contra! h; nlinarith

theorem abs_lim_sub_le {a : ℕ → ℝ} {b : ℝ} {n B : ℕ} (t : Tendsto a atTop (𝓝 b)) (two : 2 ≤ n) (l : ∀ m ≥ n, |a (m + 1) - a m| ≤ ((m : ℝ) ^ (B + 3))⁻¹) :
    |b - a n| ≤ ((n : ℝ) ^ B)⁻¹ := by
  have k m (h : n ≤ m) : |a m - a n| + ((n : ℝ) ^ B)⁻¹ / m ≤ ((n : ℝ) ^ B)⁻¹ := by
    induction m, h using Nat.le_induction with
    | base => simpa using div_le_self (a := ((n : ℝ) ^ B)⁻¹) (b := n) (by positivity) (by norm_cast; omega)
    | succ m h k =>
      have p : (2 : ℝ) ≤ m := mod_cast two.trans h
      have : ((m : ℝ) ^ (B + 3))⁻¹ + ((n : ℝ) ^ B)⁻¹ / (m + 1) ≤ ((n : ℝ) ^ B)⁻¹ / m :=
        calc _ ≤ ((n : ℝ) ^ B * (m * (m + 1)))⁻¹ + ((n : ℝ) ^ B)⁻¹ / (m + 1) := by rw [pow_add, pow_succ' _ 2]; gcongr; nlinarith
          _ = _ := by field_simp; ring
      push_cast; linarith [l m h, abs_sub_le (a (m + 1)) (a m) (a n)]
  exact le_of_tendsto (t.sub_const _).abs (eventually_atTop.2 ⟨n, fun m h => le_of_add_le_of_nonneg_left (k m h) (by positivity)⟩)

end Ladder
open Ladder

namespace Frame
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  {R : Digits L ℓ} {M : Frame Z} (c : Entropy.Leads R)

section
variable (M T) {ι : Type} (W : Loads Z ι) (μ : ι → ℕ) (N m : ℕ) [NeZero N]

theorem weigh_top_nonneg (j n z) : 0 ≤ T.weigh W z fun i ζ => pair (M.marks c μ N m 0 i ζ) (top R j n) :=
  T.weigh_nonneg W z fun _ _ _ _ => pair_mark_nonneg c (M.plain .zero ..) (by simp)

theorem pair_top_nonneg (j n t z) : 0 ≤ pair (T.mixed W (M.marks c μ N m 0) t z) (top R j n) :=
  (M.weigh_top_nonneg T c W μ N m j n z).trans (T.le_pair_mixed W (M.bddFlags_marks c μ .zero) t z (R.neutral_q _))

@[fun_prop] theorem bddFlags_plain {α : Type*} [MeasurableSpace α] {z : α → Z} (t) (h : Measurable z) :
    BddFlags fun x => T.mixed W (M.marks c μ N m 0) t (z x) := T.bddFlags_mixed W (M.bddFlags_marks c μ .zero) measurable_const h

@[fun_prop] theorem _root_.FiniteCoverTheory.Rigid.Ladder.bddReal_burden {α : Type*} [MeasurableSpace α] {z : α → Z} (h : Measurable z) :
    BddReal fun x => T.burden W (z x) :=
  ⟨Finset.measurable_sum _ fun i _ => (T.bddReal_total (W.confined i) h).1,
    (exists_burden_le W T).imp fun _ l _ => (abs_of_nonneg (T.burden_nonneg ..)).trans_le (l.2 _)⟩

theorem liesOn_below (t z) : LiesOn R (↑(digits M.D m (m + 1 : ℕ)))ᶜ (T.mixed W (M.marks c μ N m 0) t z) :=
  T.on_mixed W (M.bddFlags_marks c μ .zero) t z fun i _ ζ => M.liesOn_marks c μ (dependsOn_univ _)
    (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega) (by simp) (by simp)

end

namespace Integral
variable [SlidingFunctions.Values T] [LieValues T] (h : M.Integral T)
include h

theorem pair_top : ∀ᶠ C in atTop, ∀ d, IsGauge d → ∀ A, ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, 0 < ε n ∧ ∀ ⦃ι N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n →
    ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, pair (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R M.D n) ≤ ε n := by
  filter_upwards [eventually_all.2 fun l => exists_null h l (two_le_base (ℓ := ℓ)), eventually_ge_atTop 4] with C null four d g A
  refine exists_tiny (P := fun n ε => ∀ ⦃ι N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n →
    ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, pair (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R M.D n) ≤ ε) fun B => ?_
  choose K null using fun l => null l A ((B + 1 + A + A) * 3)
  obtain ⟨K', k⟩ := Finite.exists_le K
  obtain ⟨V, _, row⟩ := Ladder.exists_row_le M A
  have := base_pos (ℓ := ℓ)
  set E := 6 * M.D * ℓ + (2 * M.D * V + ℓ) with hE
  have pw : 0 ≤ perturbationRadius c E := wobble_nonneg c (by positivity)
  filter_upwards [eventually_all.2 null, M.level_pairing c T g A (B + 1 + K'), tiny_size ℓ four ((B + 1 + A + A) * 3), eventually_cast_ge 1,
    eventually_cast_ge (2 + M.D * ((8 * A + 4) * perturbationRadius c E + 2))] with n null law size one large ι N W μ F t ξ far
  have := F.digits
  choose! a law using law F t
  rw [abs_of_nonneg (by positivity)] at size
  have high : √n ≥ (n : ℝ) ^ (4⁻¹ : ℝ) := sqrt_eq_rpow _ ▸ rpow_le_rpow_of_exponent_le one (by norm_num)
  have small : ((n : ℝ) ^ (B + 1 + K'))⁻¹ ≤ ((n : ℝ) ^ (B + 1))⁻¹ := inv_pow_le_inv_pow_of_le one (by simp)
  have key : ∀ j ≤ M.D, a j ≤ (1 + j * ((8 * A + 4) * perturbationRadius c E + 2)) * ((n : ℝ) ^ (B + 1))⁻¹ := by
    intro j; induction j with
    | zero => exact fun l => le_of_abs_le (by simpa [top, digits] using (law 0 l ξ far).trans small)
    | succ j ih =>
      intro l
      obtain ⟨S, sub, ms, vol, s⟩ := null ⟨j, l⟩
      simp only [pow_add _ (B + 1) K', mul_inv] at law
      refine (le_of_test (e := (8 * A + 4) * perturbationRadius c E * ((n : ℝ) ^ (B + 1))⁻¹) (by fun_prop) (by fun_prop) (by positivity) (by positivity)
        (law j (by omega) _ high) (law _ l _ high) ms ?_ fun z m => ?_).trans (by push_cast; linarith [ih (by omega)])
      · rw [measureReal_restrict_apply ms, Set.inter_eq_left.2 sub]; exact (inv_pow_le_inv_pow_of_le one (k _)).trans vol
      obtain ⟨τ, near, zero⟩ := s z m
      refine (pair_step (ε := E * ((n : ℝ) ^ ((B + 1 + A + A) * 3))⁻¹) T W M c μ ⟨j, l⟩ t z ?_ near ?_ (zero.mono fun ω o i m s => ?_)).trans
        (add_le_add le_rfl ?_)
      · exact (one_le_exp (by positivity)).trans ((div_le_iff₀' (by positivity)).1 size)
      · rw [hE, add_mul (6 * M.D * ℓ : ℝ)]; exact le_add_of_le_of_nonneg (le_of_eq (by field_simp)) (by positivity)
      · have u := F.support i m _ s
        grw [F.size i m, row _ u]
        calc _ = 2 * M.D * V * (exp (n / C) / ℓ ^ n) + ℓ * (exp (n / C) * ‖(M.val τ (T.θ ω * z⁻¹) : UnitAddCircle)‖) := by ring
          _ ≤ _ := by grw [size, o u, ← add_mul]; gcongr; exact le_add_of_nonneg_left (by positivity)
      refine (mul_le_mul_of_nonneg_right (F.burden_le T z) (wobble_nonneg c (by positivity))).trans_eq ?_
      rw [perturbationRadius, perturbationRadius, mul_rpow (by positivity) (by positivity), inv_rpow (by positivity), pow_mul,
        show (3⁻¹ : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by simp, pow_rpow_inv_natCast (by positivity) (by simp)]
      field_simp; ring
  refine mean_le (fun z => |pair (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R M.D n) - a M.D| + a M.D) (.of_forall fun _ => by grind) ?_
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const, probReal_univ, one_smul]
  have := mul_le_mul_of_nonneg_right large (show 0 ≤ ((n : ℝ) ^ (B + 1))⁻¹ by positivity)
  rw [show n * ((n : ℝ) ^ (B + 1))⁻¹ = ((n : ℝ) ^ B)⁻¹ by field_simp; ring] at this
  linarith [law _ le_rfl ξ far, key _ le_rfl]

theorem d2_top : ∀ᶠ C in atTop, ∀ d, IsGauge d → ∀ A, ∃ ε, Tiny ε ∧ ∀ᶠ n in atTop, ∀ ⦃ι N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n →
    ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ), ∫ z in unitBand Z ξ, d2 (T.mixed W (M.marks c μ N (n + 1) 0) t z + T.burden W z • top R M.D n)
      (T.mixed W (M.marks c μ N n 0) t z + T.burden W z • top R M.D n) ≤ ε n := by
  filter_upwards [h.pair_top c, eventually_ge_atTop 4] with C k four d g A
  obtain ⟨ε, tε, k⟩ := k d g A
  obtain ⟨V, _, row⟩ := Ladder.exists_row_le M A
  let e (n : ℕ) := 2 * perturbationRadius c (exp (n / C) / ℓ ^ n) + perturbationRadius c (M.D * V * (exp (n / C) / ℓ ^ n))
  have te : Tiny e := ((tiny_perturbationRadius c (tiny_size ℓ four)).mul_left (.const 2)).add (tiny_perturbationRadius c ((tiny_size ℓ four).mul_left (.const _)))
  have pe n : 0 ≤ e n := by have := c.C_pos; unfold e perturbationRadius; positivity
  refine ⟨fun n => (n ^ A * (n ^ A * (8 * A + 4)) + 1) * √(ε n) + n ^ A * (n ^ A * (8 * A + 4)) * e n, by clear_value e; tiny,
    k.mono fun n ⟨p, k⟩ ι N W μ F t ξ far => ?_⟩
  have := F.digits; have := base_pos (ℓ := ℓ); have le := F.burden_le T
  dsimp only; generalize (n ^ A * (n ^ A * (8 * A + 4)) : ℝ) = w at le
  have := (T.burden_nonneg W 1).trans (le 1)
  have b n := M.bddFlags_marks (N := N) (n := n) c μ .zero
  refine mean_le (fun z => w / √(ε n) * pair (T.mixed W (M.marks c μ N (n + 1) 0) t z) (top R M.D n) + (√(ε n) + w * e n)) (.of_forall fun z => ?_) ?_
  · refine (T.d2_le_given W (b _) t z (b n) (R.neutral_q _) (fun i _ ζ => M.liesOn_marks c μ (S := (↑(digits M.D n (n + 1 : ℕ)))ᶜ) (dependsOn_univ _)
      (fun j m => by obtain ⟨_, _, _, _, _, rfl⟩ := mem_digits.1 m; simp; omega) (by simp) (by simp))
      ((liesOn_ones R _).compl disjoint_compl_right)).trans ?_
    rw [← add_assoc]; refine add_le_add ?_ ((weigh_le W T z (fun i => ((b _ i).add (.const _)).d2 ((b _ i).add (.const _))) fun i m ζ s => ?_).trans
      (mul_le_mul_of_nonneg_right (le z) (pe n)))
    · have a := M.pair_top_nonneg T c W μ N (n + 1) M.D n t z
      have := T.burden_nonneg W z
      grw [← M.weigh_top_nonneg T c W μ N (n + 1) M.D n z, sub_zero, le z]
      refine sqrt_le_iff.2 ⟨by positivity, le_trans ?_ (four_mul_le_sq_add _ _)⟩; field_simp; nlinarith
    refine (M.d2_marks_level (t := 1) c μ .zero n.le_succ i ζ (inv_le_one_of_one_le₀ (one_le_sqrt.2 (mod_cast NeZero.pos N)))).trans'
      (by simp) |>.trans ?_
    unfold e slack; gcongr 2 * perturbationRadius c ?_ + perturbationRadius c ?_
    · rw [← one_div]; gcongr; exact one_le_exp (by positivity)
    · grw [row _ (F.support i m ζ s), ← F.size i m]; exact le_of_eq (by ring)
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const, probReal_univ, one_smul, integral_const_mul]
  grw [k F t ξ far]; rw [div_mul_comm, div_sqrt]; exact le_of_eq (by ring)

theorem near_coh : ∀ᶠ C in atTop, ∀ d, IsGauge d → ∀ A B : ℕ, ∀ᶠ n in atTop, ∀ ⦃ι N⦄ ⦃W : Loads Z ι⦄ ⦃μ⦄, Fits ℓ d A C W μ N n →
    |M.coh W T c μ N 0 - T.remoteBandCoherence W (M.marks c μ N n 0)| ≤ ((n : ℝ) ^ B)⁻¹ := by
  filter_upwards [h.pair_top c, h.d2_top c] with C a b d g A B
  obtain ⟨ε, tε, a⟩ := a d g A; obtain ⟨η, tη, b⟩ := b d g A; obtain ⟨ν, tν, k⟩ := M.level_norm c T g A
  have t : Tiny fun n => 2 * (n ^ A * (n ^ A * (8 * A + 4))) * ((1 + √M.D) * η n + ε n) + (ν n + ν n) := by tiny
  filter_upwards [eventually_forall_ge_atTop.2 (a.and (b.and (k.and (t (B + 3))))), eventually_ge_atTop 2] with n all two ι N W μ F
  have := F.digits
  refine abs_lim_sub_le (M.tendsto_coh W T c μ .zero) two fun m l => ?_
  obtain ⟨⟨-, a⟩, b, ⟨-, k⟩, t⟩ := all m l
  replace F := F.mono l; have le := F.burden_le T
  refine le_trans ?_ (le_of_abs_le t); generalize (m ^ A * (m ^ A * (8 * A + 4)) : ℝ) = w at le
  have := (T.burden_nonneg W 1).trans (le 1)
  let Y n := T.mixed W (M.marks c μ N n 0) 0
  have _ n : BddFlags (Y n) := M.bddFlags_plain T c W μ N n 0 measurable_id
  let x n := T.remoteBandCoherence W (M.marks c μ N n 0)
  suffices ∫ _ in unitBand Z ((m : ℝ) ^ (4⁻¹ : ℝ)), |x (m + 1) - x m| ≤ _ by rwa [integral_const, probReal_univ, one_smul] at this
  refine mean_le (fun z => 2 * w * ((1 + √M.D) * d2 (Y (m + 1) z + T.burden W z • top R M.D m) (Y m z + T.burden W z • top R M.D m) +
    pair (Y (m + 1) z) (top R M.D m)) + (|‖Y (m + 1) z‖ ^ 2 - x (m + 1)| + |‖Y m z‖ ^ 2 - x m|)) (.of_forall fun z => ?_) ?_
  · have p := T.burden_nonneg W z
    have q : 0 ≤ pair (Y (m + 1) z) _ := M.pair_top_nonneg T c W μ N (m + 1) M.D m 0 z
    have o : pair (Y m z) (top R M.D m) = 0 := by
      rw [(R.factors disjoint_compl_left).pair_eq (M.liesOn_below T c W μ N m 0 z) (liesOn_ones R _)]; simp
    have u n : ‖Y n z + T.burden W z • top R M.D m‖ ≤ w * (1 + √M.D) := by
      grw [Flag.norm_add_le, Flag.norm_smul _ p, norm_top, norm_le_burden W T (M.bddFlags_marks c μ .zero) (M.norm_marks_le c μ), le z]; linarith
    have v : |‖Y (m + 1) z + T.burden W z • top R M.D m‖ ^ 2 - ‖Y m z + T.burden W z • top R M.D m‖ ^ 2| ≤
        (w * (1 + √M.D) + w * (1 + √M.D)) * d2 (Y (m + 1) z + T.burden W z • top R M.D m) (Y m z + T.burden W z • top R M.D m) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _))]
      exact mul_le_mul (add_le_add (u _) (u _)) (abs_norm_sub_le ..) (abs_nonneg _) (by positivity)
    simp only [Flag.norm_add_sq, pair_smul_right _ _ p, o] at v
    have := mul_le_mul_of_nonneg_right (le z) q; have := mul_nonneg p q
    grind
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const_mul, Box.mean_add (by fun_prop) (by fun_prop), Box.mean_add (by fun_prop) (by fun_prop),
    integral_const_mul]
  gcongr
  exacts [b F 0 _ le_rfl, a F 0 _ le_rfl, k F .zero _ le_rfl 0 _ le_rfl, k F .zero _ m.le_succ 0 _ le_rfl]

end Integral
end Frame
end FiniteCoverTheory.Rigid
