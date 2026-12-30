import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.UnshiftedMarks
import Gln.GaussianModel.FiniteCovers.Rigidity.LevelInduction.LowLevelCoherence

noncomputable section
namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real

variable {Z : Flow}

theorem IsRegion.isSteady {κ : Z → ℝ} (h : IsRegion κ) : IsSteady κ := h.smooth.isSteady (.of_continuous h.smooth.continuous h.compact)

theorem exists_fits {ι : Type} {ℓ : ℕ} [NeZero ℓ] (W : Loads Z ι) (μ : ι → ℕ) (N : ℕ) [NeZero N] {δ : ι → Z → Controls ℓ → UnitAddCircle} (h : IsShift δ)
    (p : 1 ≤ W.price) (k : ∀ i, Smooth (W.κ i)) (s : ∀ i u, Smooth (δ i · u)) :
    ∃ d A, IsGauge d ∧ ∀ C > 0, ∀ᶠ n in atTop, Fits ℓ d A C W μ N n ∧ Gentle d W N n δ := by
  obtain ⟨K, dep⟩ := h.2
  choose a ga k using k; choose b gb s using s
  choose e int pos st using fun i => eventually_steady (W.confined i) (k i)
  let u (v : K → Fin ℓ) : Controls ℓ := fun j => if m : j ∈ K then v ⟨j, m⟩ else 0
  obtain ⟨d, g, l⟩ := exists_gauge (d := Sum.elim (fun i : W.index => a i) fun i : W.index × (K → Fin ℓ) => b i.1 (u i.2)) (by simp [ga, gb])
  obtain ⟨B, -, sup⟩ := exists_support W
  refine ⟨d, ⌈B⌉₊ + 1, g, fun C pC => ?_⟩
  filter_upwards [eventually_ge_atTop W.index.card, eventually_cast_ge W.price, eventually_cast_ge (∫ ζ, ∑ i ∈ W.index, e i ζ), eventually_cast_ge (ℓ ^ N),
    W.index.eventually_all.2 fun i _ => (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (Nat.cast_pos.2 pC))).eventually_ge_atTop
      (ℓ ^ N * μ i : ℝ)] with n card price small big size
  have w : n ≤ n ^ (⌈B⌉₊ + 1) := Nat.le_self_pow (by simp) n
  refine ⟨⟨‹_›, card.trans w, ⟨p, price.trans (mod_cast w)⟩, fun i m ζ z => (sup i m ζ z).trans (by push_cast; linarith [Nat.le_ceil B]),
    fun r m => ⟨_, (integrable_finsetSum W.index fun i _ => int i).mul_const r, ?_, fun i j ζ u x y => ?_⟩, size⟩, h, fun i j ζ v x r _ le => ?_⟩
  · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (small.trans (mod_cast w)) m.1.le
  · exact (st i r m ζ u ((l (.inl ⟨i, j⟩) u).trans x) y).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => pos i ζ) j) m.1.le)
  have eq ζ : δ i ζ x = δ i ζ (u (K.restrict x)) := dep i ζ fun _ m => by simp_all [u]
  rw [eq, eq]; exact mul_le_mul (by linarith [add_one_le_exp n]) ((s i _ ζ v).trans ((l (.inr (⟨i, j⟩, K.restrict x)) v).trans le)) dist_nonneg (exp_nonneg _)

theorem Ladder.pow_le_exp (b n : ℕ) : (b : ℝ) ^ n ≤ exp (n * b) := by rw [exp_nat_mul]; gcongr; linarith [add_one_le_exp b]

namespace Frame
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} [SlidingFunctions.Values T]
  [LieValues T] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} {M : Frame Z} (c : Entropy.Leads R)

variable (M T) in
theorem mean_coh {ι : Type} (W : Loads Z ι) (μ : ι → ℕ) (N : ℕ) [NeZero N] {δ} (h : IsShift δ) (p : 1 ≤ W.price) (k : ∀ i, Smooth (W.κ i))
    (s : ∀ i u, Smooth (δ i · u)) : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t, ∀ ξ ≥ (n : ℝ) ^ (4⁻¹ : ℝ),
      ∫ z in unitBand Z ξ, |‖T.mixed W (M.marks c μ N n δ) t z‖ ^ 2 - M.coh W T c μ N δ| ≤ ε := fun ε e => by
  obtain ⟨d, A, g, f⟩ := exists_fits W μ N h p k s
  obtain ⟨η, t, l⟩ := M.level_norm c T g A
  filter_upwards [f 1 one_pos, l, t.eventually_le (half_pos e), Metric.tendsto_nhds.1 (M.tendsto_coh (N := N) W T c μ h) _ (half_pos e)]
    with n f l a b t ξ far
  have : BddFlags (T.mixed W (M.marks c μ N n δ) t) := T.bddFlags_mixed W (M.bddFlags_marks c μ h) measurable_const measurable_id
  refine Box.mean_le _ (.of_forall fun z => abs_sub_le _ (T.remoteBandCoherence W (M.marks c μ N n δ)) _) ?_
  rw [Box.mean_add (by fun_prop) (by fun_prop), integral_const, probReal_univ, one_smul]
  rw [Real.dist_eq] at b; linarith [l.2 f.1 f.2 n n.le_succ t ξ far]

theorem Integral.le_coh (h : M.Integral T) : ∃ C : ℕ, 0 < C ∧ ∀ κ, IsSteady κ → ∫ ζ, κ ζ = 1 → ∀ A : ℕ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
    ∀ ⦃ι⦄ (W : Loads Z ι) (μ) (N : ℕ), 4 * c.C ≤ √N → (∀ i ∈ W.index, W.κ i = κ) → W.index.card ≤ n → W.price ∈ Set.Icc (1 : ℝ) (n ^ A) →
      (∀ i ∈ W.index, ℓ ^ N * (μ i : ℕ) ≤ exp (n / C)) → W.index.card ^ 2 / (4 * (W.index.card + 2 * M.D * n / N)) ≤ M.coh W T c μ N 0 + ε := by
  obtain ⟨C, k, p⟩ := ((h.near_coh c).and (eventually_gt_atTop 0)).exists
  refine ⟨C, p, fun κ s one A ε e => ?_⟩
  have pos {N : ℕ} (l : 4 * c.C ≤ √N) : NeZero N := ⟨by rintro rfl; simp at l; linarith [c.C_pos]⟩
  by_cases con : Confined κ
  swap
  · refine .of_forall fun n ι W μ N l w _ _ _ => ?_
    have := pos l; have := M.coh_nonneg (N := N) W T c μ .zero
    rw [Finset.eq_empty_of_forall_notMem fun i m => con (w i m ▸ W.confined i)]; simp; positivity
  obtain ⟨d, g, f⟩ := s.exists_fits con
  obtain ⟨B, f, le⟩ := (f.and (eventually_gt_atTop A)).exists
  filter_upwards [f, k d g B 1, eventually_cast_ge 1, eventually_cast_ge ε⁻¹, (slack_arbitrarily_small c).eventually_le_const (u := 16⁻¹) (by simp)]
    with n f k n1 big sl ι W μ N l w card price size
  have := pos l
  have a := neg_le_of_abs_le (k (f (NeZero.pos N) w (card.trans (Nat.le_self_pow (by omega) n)) ⟨price.1, price.2.trans (pow_le_pow_right₀ n1 le.le)⟩ size))
  have b := Ladder.le_remoteBandCoherence c T M W μ l sl
  rw [Finset.sum_congr rfl fun i m => show ∫ ζ, W.κ i ζ = 1 from w i m ▸ one, Finset.sum_const, nsmul_one] at b
  refine (div_le_of_le_mul₀ (by positivity) (T.remoteBandCoherence_nonneg W (M.constantMarks c μ .zero)) b).trans ?_
  rw [pow_one] at a; linarith [inv_le_of_inv_le₀ e big]

theorem Integral.le_coh_run (h : M.Integral T) {b : ℕ} (two : 2 ≤ b) : ∃ c₀ > 0, ∀ᶠ N in atTop, ∀ κ, IsRegion κ → ∀ A : ℕ, ∀ᶠ I : ℕ in atTop,
    ∀ W : Loads Z ℕ, W.index = .range I → (∀ i, W.κ i = κ) → W.price ∈ Set.Icc (1 : ℝ) (I ^ A) → c₀ * I ≤ M.coh W T c (b ^ ·) N 0 := by
  obtain ⟨C, p, k⟩ := h.le_coh c
  refine ⟨(8 * (1 + 2 * M.D * (C * (2 * b))) : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * c.C), eventually_cast_ge 1] with N l one κ r A
  have le I : I ≤ C * (2 * b) * I := Nat.le_mul_of_pos_left I (by positivity)
  filter_upwards [(tendsto_atTop_mono le tendsto_id).eventually (k κ r.isSteady r.integral A (8 * (1 + 2 * M.D * (C * (2 * b))) : ℝ)⁻¹ (by positivity)),
    eventually_cast_ge 1, eventually_cast_ge (N * ℓ)] with I k i1 big W e w price
  have a := k W (b ^ ·) N l (fun i _ => w i) (by simpa [e] using le I) ⟨price.1, price.2.trans (by gcongr; exact le I)⟩ fun i m => by
    have i : (i : ℝ) ≤ I := mod_cast (Finset.mem_range.1 (e ▸ m)).le
    have : (2 : ℝ) ≤ b := mod_cast two
    push_cast; grw [Ladder.pow_le_exp ℓ, Ladder.pow_le_exp b, ← exp_add, exp_le_exp]; field_simp; nlinarith
  rw [e, Finset.card_range] at a; grw [← one] at a
  refine le_of_add_le_add_right (le_trans ?_ a); push_cast; field_simp; linarith

theorem Integral.le_coh_single (h : M.Integral T) : ∃ c₀ > 0, ∀ κ, IsSteady κ → ∫ ζ, κ ζ = 1 → ∀ A : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ W : Loads Z Unit, W.index = {()} → W.κ () = κ → W.price ∈ Set.Icc (1 : ℝ) (N ^ A) → c₀ ≤ M.coh W T c (fun _ => 1) N 0 := by
  obtain ⟨C, p, k⟩ := h.le_coh c
  have := NeZero.pos ℓ
  refine ⟨(8 * (1 + 2 * M.D * (C * ℓ)) : ℝ)⁻¹, by positivity, fun κ s one A => ?_⟩
  have le N : N ≤ C * ℓ * N := Nat.le_mul_of_pos_left N (by positivity)
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 * c.C), eventually_ge_atTop 1,
    (tendsto_atTop_mono le tendsto_id).eventually (k κ s one A (8 * (1 + 2 * M.D * (C * ℓ)) : ℝ)⁻¹ (by positivity))] with N l n1 k W e w price
  refine le_of_add_le_add_right (le_of_eq_of_le ?_ (k W (fun _ => 1) N l (fun _ _ => w) (by simpa [e] using n1.trans (le N))
    ⟨price.1, price.2.trans (by gcongr; exact le N)⟩ fun _ _ => ?_))
  · rw [e, Finset.card_singleton]; push_cast; field_simp; ring
  · push_cast; grw [mul_one, Ladder.pow_le_exp ℓ, exp_le_exp]; field_simp; rfl

end Frame
end FiniteCoverTheory.Rigid
