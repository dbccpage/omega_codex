import Gln.GaussianModel.FiniteCovers.Rigidity.LastDigit

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Function Filter Topology
open Entropy (Leads)

variable {𝕜 : Type} [NormedField 𝕜] (χ : 𝕜 →+ UnitAddCircle) (b : ℕ) {Z : Flow} {ℓ N : ℕ}

structure IsBase : Prop extends IsFractional χ where
  ne_zero : (b : 𝕜) ≠ 0
  ne_one : ‖(b : 𝕜)‖ ≠ 1

def spread (u : ℕ → Controls ℓ → 𝕜) (φ : Z → 𝕜) (e i : ℕ) (ζ : Z) (x : Controls ℓ) : UnitAddCircle := χ ((b : 𝕜) ^ i / b ^ e * (u i x * φ ζ))

variable {χ b}

theorem IsBase.two_le (h : IsBase χ b) : 2 ≤ b := by
  have p := h.ne_zero; have q := h.ne_one
  rcases b with _ | _ | b <;> simp at p q ⊢

theorem IsFractional.continuous (h : IsFractional χ) : Continuous χ := AddMonoidHomClass.continuous_of_bound χ 1 (by simpa using h.norm_le)

theorem IsBase.isShift [MeasurableSpace 𝕜] [BorelSpace 𝕜] (h : IsBase χ b) {u : Controls ℓ → 𝕜} {φ : Z → 𝕜} (f : Finitary u) (m : Measurable φ)
    (F : ℕ → 𝕜 → 𝕜) (e) : IsShift (spread χ b (fun i x => F i (u x)) φ e) :=
  ⟨fun _ _ => h.continuous.measurable.comp ((m.const_mul _).const_mul _), f.imp fun _ d _ _ _ _ e => by simp only [spread, d e]⟩

variable {L : Lin} [World L] [Fact ℓ.Prime] {R : Digits L ℓ} (c : Leads R) (M : Frame Z)

variable (N) in
theorem IsBase.exists_gap [NeZero N] (h : IsBase χ b) (A : ℝ) : ∃ K ≥ 0, ∀ ε > 0, ∃ η > 0, ∃ m : ℕ, ∀ κ I W e, IsRun ‖(b : 𝕜)‖ κ I W e →
    ∃ s ⊆ W.index, s.card ≤ m ∧ ∀ n δ δ' ζ (y : ℕ → Controls ℓ → 𝕜), IsShift δ → IsShift δ' →
      (∀ i u, δ i ζ u - δ' i ζ u = χ ((b : 𝕜) ^ i / b ^ e * y i u)) → (∀ i u, ‖y i u‖ ≤ A) →
        gap W (M.marks c (b ^ ·) N n δ) (M.marks c (b ^ ·) N n δ') ζ ≤ K ∧
          ((∀ i ∈ s, ∀ u, ‖y i u‖ ≤ η) → gap W (M.marks c (b ^ ·) N n δ) (M.marks c (b ^ ·) N n δ') ζ ≤ ε) := by
  have P := pow_pos (base_pos (ℓ := ℓ)) N
  refine (exists_perturbationRadius c (norm_pos_iff.2 h.ne_zero) h.ne_one (ℓ ^ N * A)).imp fun K ⟨o, w⟩ => ⟨o, fun ε p => ?_⟩
  obtain ⟨η, q, m, w⟩ := w ε p
  refine ⟨η / ℓ ^ N, by positivity, m, fun κ I W e r => (w Z κ I W e r).imp fun s ⟨a, k, w⟩ => ⟨a, k, fun n δ δ' ζ y H H' E l => ?_⟩⟩
  have o : 0 ≤ A := (_root_.norm_nonneg _).trans (l 0 0)
  have v (x : ℕ → ℝ) (k : ∀ i u, ℓ ^ N * ‖y i u‖ ≤ x i) := Finset.sum_le_sum (s := W.index) fun i _ =>
    M.d2_marks_le (N := N) (n := n) (i := i) (ζ := ζ) (ε := ‖(b : 𝕜)‖ ^ i / ‖(b : 𝕜)‖ ^ e * x i) c (b ^ ·) H H' fun u => by
      rw [dist_eq_norm, E]; refine (mul_le_mul_of_nonneg_left (h.norm_le _) P.le).trans ?_
      rw [norm_mul, norm_div, norm_pow, norm_pow, mul_left_comm]; gcongr; exact k i u
  replace l i u := mul_le_mul_of_nonneg_left (l i u) P.le
  refine ⟨(v _ l).trans (w _ fun _ => ⟨by positivity, le_rfl⟩).1, fun u => (v (fun i => if i ∈ s then min (ℓ ^ N * A) η else ℓ ^ N * A) fun i x => ?_).trans
    ((w _ fun i => ⟨by positivity, by split_ifs <;> simp⟩).2 (by simp +contextual))⟩
  split_ifs with j; exacts [le_min (l ..) ((le_div_iff₀' P).1 (u i j x)), l ..]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z) {κ : Z → ℝ} {r : ℝ}

theorem Separate.exists_smooth [NeZero N] [SlidingFunctions.Values T] {ι} {W : Loads Z ι} {μ δ} (s : Separate W μ κ) (h : IsShift δ) {ε : ℝ} (p : 0 < ε) :
    ∃ δ₀, IsShift δ₀ ∧ (∀ i u, Smooth (δ₀ i · u)) ∧ ∀ δ', IsShift δ' → |M.coh W T c μ N (δ + δ') - M.coh W T c μ N (δ₀ + δ')| ≤ ε := by
  obtain ⟨K, d⟩ := h.2
  let v (a : K → Fin ℓ) : Controls ℓ := fun j => if m : j ∈ K then a ⟨j, m⟩ else 0
  choose g S t using fun i a => exists_smooth_tendsto (h.1 i (v a))
  let f k ζ := ∑ i ∈ W.index, min 2 (perturbationRadius c (ℓ ^ N * ∑ a, dist (g i a k ζ) (δ i ζ (v a))))
  have l k ζ : |f k ζ| ≤ W.index.card • 2 := (abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_min zero_le_two (wobble_nonneg c (by positivity)))).trans_le
    (Finset.sum_le_card_nsmul _ _ _ fun _ _ => min_le_left ..)
  have B k : BddReal (f k) := ⟨Finset.measurable_sum _ fun i _ => measurable_const.min ((continuous_perturbationRadius c).measurable.comp
    ((Finset.measurable_sum _ fun a _ => (S i a k).continuous.measurable.dist (h.1 i _)).const_mul _)), _, l k⟩
  have lim := tendsto_integral_of_dominated_convergence (F := fun k ζ => κ ζ * f k ζ) (f := fun _ => 0) (μ := volume) (fun ζ => ‖κ ζ‖ * W.index.card • 2)
    (fun k => (s.confined.mul (B k)).measurable.aestronglyMeasurable) (s.confined.integrable_volume.norm.mul_const _)
    (fun k => .of_forall fun ζ => norm_mul_le_of_le le_rfl (l k ζ)) (by
      filter_upwards [W.index.eventually_all.2 fun i _ => eventually_all.2 (t i)] with ζ t
      simpa [f] using (tendsto_finsetSum W.index fun i m => (tendsto_const_nhds (x := 2)).min (((continuous_perturbationRadius c).tendsto _).comp
        ((tendsto_finsetSum .univ fun a _ => tendsto_iff_dist_tendsto_zero.1 (t i m a)).const_mul ((ℓ : ℝ) ^ N)))).const_mul (κ ζ))
  obtain ⟨k, e⟩ := ((lim.const_mul 2).eventually_le_const (u := ε) (by simpa)).exists
  have H : IsShift fun i ζ (u : Controls ℓ) => g i (K.restrict u) k ζ :=
    ⟨fun _ _ => (S ..).continuous.measurable, K, fun _ _ _ _ e => by simp only [K.dependsOn_restrict e]⟩
  refine ⟨_, H, fun _ _ => S .., fun δ' h' => ?_⟩
  have w n ζ : gap W (M.marks c μ N n (_ + δ')) (M.marks c μ N n (δ + δ')) ζ ≤ f k ζ := Finset.sum_le_sum fun i _ =>
    le_min (d2_mark_le_two ..) (M.d2_marks_le c μ (H.add h') (h.add h') fun u => by
      gcongr; simp only [Pi.add_apply, dist_add_right]; rw [d i ζ (y := v (K.restrict u)) (by simp +contextual [v])]
      exact Finset.single_le_sum (f := fun a => dist (g i a k ζ) (δ i ζ (v a))) (fun _ _ => dist_nonneg) (Finset.mem_univ _))
  have x := s.coh_le (N := N) c T M (H.add h') (h.add h') (B k) fun n ζ _ => w n ζ
  have y := s.coh_le (N := N) c T M (h.add h') (H.add h') (B k) fun n ζ _ => (Finset.sum_congr rfl fun _ _ => d2_comm ..).trans_le (w n ζ)
  exact abs_le.2 ⟨by linarith, by linarith⟩

structure Keeps (b N : ℕ) (c : Leads R) (M : Frame Z) (T : SlidingFunctions.Tower D Z) (r : ℝ) (Δ : ℕ → ℕ → Z → Controls ℓ → UnitAddCircle) : Prop where
  shift (e) : IsShift (Δ e)
  le {κ : Z → ℝ} : IsRegion κ → ∀ ε > 0, ∃ η > 0, ∀ᶠ I in atTop, ∀ W e, IsRun r κ I W e → ∀ δ, IsShift δ →
    M.coh W T c (b ^ ·) N 0 ≤ M.coh W T c (b ^ ·) N δ + η → M.coh W T c (b ^ ·) N 0 ≤ M.coh W T c (b ^ ·) N (δ + Δ e) + ε

namespace Keeps
variable {c M T} {Δ Δ' : ℕ → ℕ → Z → Controls ℓ → UnitAddCircle}

theorem zero : Keeps b N c M T r 0 := ⟨fun _ => .zero, fun _ ε p => ⟨ε, p, by simp⟩⟩

theorem add (h : Keeps b N c M T r Δ) (k : Keeps b N c M T r Δ') : Keeps b N c M T r (Δ + Δ') := ⟨fun e => (h.1 e).add (k.1 e), fun s ε p => by
  obtain ⟨η, q, a⟩ := k.2 s ε p
  obtain ⟨η', q, a'⟩ := h.2 s η q
  exact ⟨η', q, (a.and a').mono fun I a W e r δ d l => by simpa [add_assoc] using a.1 W e r _ (d.add (h.1 e)) (a.2 W e r δ d l)⟩⟩

theorem of_smooth [NeZero N] [SlidingFunctions.Values T] (two : 2 ≤ b) (s : ∀ e, IsShift (Δ e))
    (h : ∀ κ, IsRegion κ → ∀ ε > 0, ∃ η > 0, ∀ᶠ I in atTop, ∀ W e, IsRun r κ I W e → ∀ δ, IsShift δ → (∀ i u, Smooth (δ i · u)) →
      M.coh W T c (b ^ ·) N 0 ≤ M.coh W T c (b ^ ·) N δ + η → M.coh W T c (b ^ ·) N 0 ≤ M.coh W T c (b ^ ·) N (δ + Δ e) + 5 * ε) :
    Keeps b N c M T r Δ := ⟨s, fun k ε p => by
  obtain ⟨η, q, a⟩ := h _ k (ε / 6) (by positivity)
  refine ⟨η / 2, by positivity, a.mono fun I a W e r δ d l => ?_⟩
  obtain ⟨δ₀, H, S, w⟩ := (r.separate k two).exists_smooth (N := N) (ε := min (η / 2) (ε / 6)) c M T d (by positivity)
  have x := abs_le.1 ((w 0 .zero).trans (min_le_left ..)); have y := abs_le.1 ((w _ (s e)).trans (min_le_right ..))
  simp only [add_zero] at x
  linarith [y.1, a W e r δ₀ H S (by linarith [x.2])]⟩

end Keeps

variable (χ b N) in
def slidingFunctions₂ [MeasurableSpace 𝕜] [BorelSpace 𝕜] [ProperSpace 𝕜] : Submodule 𝕜 (Z → 𝕜) where
  carrier := {φ | (Measurable φ ∧ IsLocallyBounded φ) ∧ ∀ u, Finitary u → Keeps b N c M T ‖(b : 𝕜)‖ (spread χ b (fun _ => u) φ)}
  zero_mem' := ⟨⟨measurable_const, fun _ => ⟨0, by simp⟩⟩, fun _ _ => by rw [show spread χ b _ (0 : Z → 𝕜) = 0 by ext; simp [spread]]; exact .zero⟩
  add_mem' h k := ⟨⟨h.1.1.add k.1.1, fun B => let ⟨_, a⟩ := h.1.2 B; let ⟨_, b⟩ := k.1.2 B; ⟨_, fun ζ l => norm_add_le_of_le (a ζ l) (b ζ l)⟩⟩,
    fun u f => by convert (h.2 u f).add (k.2 u f); ext; simp [spread, mul_add]⟩
  smul_mem' a _ h := ⟨⟨h.1.1.const_mul a, fun B => let ⟨_, b⟩ := h.1.2 B; ⟨_, fun ζ l => norm_mul_le_of_le le_rfl (b ζ l)⟩⟩,
    fun u f => by convert h.2 _ (f.map (· * a)) using 1; ext; simp [spread, mul_assoc]⟩

end FiniteCoverTheory.Rigid
