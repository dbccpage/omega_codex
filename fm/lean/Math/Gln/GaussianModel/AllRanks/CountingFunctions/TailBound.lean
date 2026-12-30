import Gln.GaussianModel.AllRanks.CountingFunctions.StableHullConsequences

noncomputable section
namespace Grand.Count.Stable
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I : Type} {φ : Scaling k} {H : Sizes k} {𝒰 : Ultrafilter I} {d : ℕ} (𝓢 : Stable φ H 𝒰 d)
  {N P T Y Z : I → Sys Ω} {κ : I → ℝ} {Λ ε σ c : ℝ}

variable {𝓢} in
theorem Efficient.le (e : 𝓢.Efficient T κ) (x : Systems k 𝒰 N) (sub : ∀ᶠ n in 𝒰, (Y n).IsSub k (T n * N n))
    (share : Tendsto (fun n => (Y n).rank / (T n * N n).rank) 𝒰 (𝓝 σ))
    (corank : Tendsto (fun n => ((T n * N n).size - (Y n).size) / (T n * N n).rank / κ n) 𝒰 (𝓝 c)) (σ0 : 0 < σ) (l : 0 ≤ Λ) :
    𝓢.hull N Λ ≤ σ * 𝓢.hull Y Λ + c := by
  refine (le_of_small (f := fun ε => σ * 𝓢.hull Y Λ + 8 * ε * Λ + (1 + ε) * c) (fun ε ε0 ε1 => ?_) (by fun_prop)).trans_eq (by simp)
  obtain ⟨S, κ', s, s', h⟩ := e.controls ε0 ε1 x ((IsPart.of_tendsto (e.over.mul x) sub share σ0).systems (e.over.mul x))
  refine le_of_tendsto_of_tendsto (s.tendsto l) (((share.mul (s'.tendsto l)).add_const _).add (corank.const_mul _)) ?_
  filter_upwards [h, x, sub] with n h x sub
  have := e.pos n
  have := s.pos n
  exact (div_le_iff₀ (s.pos n)).2 ((h x sub (by positivity)).trans_eq (by field_simp))

theorem exists_efficient : ∃ W, H.Bounded 𝒰 W ∧ ∀ N a, Systems k 𝒰 N → ∃ P κ, 𝓢.Efficient (P * φ.dyadic W a) κ ∧ 𝓢.Reads P κ N := by
  obtain ⟨W, v, w, v0, e⟩ := 𝓢.big
  have o := w.systems.dyadic φ
  refine ⟨W, w, fun N a x => ?_⟩
  obtain ⟨P, κ, h⟩ := 𝓢.exists_reads (Sum.elim ![φ.dyadic W a, N] (φ.dyadic W a * φ.dyadic W ·))
  have b : 𝓢.Reads P κ N := h (.inl 1) x
  have t := 𝓢.efficient (P := P) (κ := κ) 𝓢 (.id Ω) (fun _ _ => rfl) (fun _ _ _ => rfl) (by simpa using b.negligible) w v0 v0 (by simpa using e) e a
    (h (.inl 0) (o a)) fun c => h (.inr c) ((o a).mul (o c))
  simp only [sysMap_id, div_self v0.ne', one_mul] at t
  exact ⟨P, κ, t, b⟩

theorem tail_one : ∃ C > 0, ∀ N s Λ, 0 ≤ Λ → H.Within 𝒰 N 1 s → 𝓢.hull N Λ ≤ C * (1 + s * Λ) := by
  obtain ⟨v, v0, one⟩ : ∃ v > 0, 𝓢.hull 1 (3 * v) ≤ v := by
    obtain ⟨W, v, w, v0, e⟩ := 𝓢.big
    exact ⟨v, v0, (𝓢.hull_le_mul .one w.systems (by positivity)).trans (by rw [one_mul, e _ (by positivity)]; simp)⟩
  have z : 0 ≤ 3 * v := by positivity
  obtain ⟨δ, δ0, small⟩ := 𝓢.small .one z v0
  obtain ⟨W, w, h⟩ := 𝓢.exists_efficient
  refine ⟨3 * v + 2 / δ, by positivity, fun N s Λ l n => ?_⟩
  have x := n.systems
  have s0 := n.nonneg zero_le_one
  have spare : 0 ≤ 2 / δ + 3 * v * s * Λ := by positivity
  refine (le_of_small (f := fun θ => 3 * v + Λ * (θ + 2 * (s + 6 * θ) / δ)) (fun θ θ0 _ => ?_) (by fun_prop)).trans
    (by linear_combination spare)
  obtain ⟨a, near, low⟩ := (((𝓢.tendsto_hull_dyadic w x z).eventually_le_const (lt_add_of_pos_right _ (mul_pos v0 θ0))).and
    (tendsto_two_zpow.eventually (w.eventually_flow 𝓢.scales one_pos θ0))).exists
  obtain ⟨P, κ, t, b⟩ := h _ a ((w.systems.dyadic φ a).mul x)
  have o := t.over.mul x
  obtain ⟨Y, σ, ⟨σ0, -⟩, sub, share, corank, tan⟩ := exists_minimisers o b.pos z
  have eq {Λ} (l : 0 ≤ Λ) : hullIn k 𝒰 (P * φ.dyadic W a * N) κ Λ = 𝓢.hull (φ.dyadic W a * N) Λ := by rw [mul_assoc, b.eq l]
  specialize tan Λ l
  rw [eq z] at tan corank
  rw [eq l] at tan
  suffices σ ≤ θ + 2 * (s + 6 * θ) / δ by
    linear_combination 𝓢.hull_le_mul_left x (w.systems.dyadic φ a) l + tan + 𝓢.hull_le b.over z + Λ * this + 3 * v * σ0
  by_contra! big
  have q : 0 ≤ 2 * (s + 6 * θ) / δ := by positivity
  have σ0 : 0 < σ := by linarith
  have y : H.Within 𝒰 Y 1 δ := by
    have all := n.mul ((b.negligible θ θ0).mul low zero_le_one) zero_le_one
    rw [mul_comm N] at all
    refine (all.part (half_pos σ0) ?_ zero_le_one).mono ((div_le_comm₀ δ0 (half_pos σ0)).1 (by linear_combination big / 2 + θ0 / 2))
    filter_upwards [o, sub, share.eventually_const_le (half_lt_self σ0)] with n x y l using ⟨y, (le_div_iff₀ x.pos).1 l⟩
  have := small Y y
  rw [mul_one] at this
  have : σ ≤ θ := le_of_mul_le_mul_left (by linear_combination t.le x sub share corank σ0 z + σ * (this + one) + near) v0
  linarith

theorem tail : ∃ C > 0, ∀ N T s Λ, 0 < T → 0 ≤ Λ → H.Within 𝒰 N T s → 𝓢.hull N Λ ≤ C * (T ^ d + s / T * Λ) := by
  obtain ⟨C, C0, h⟩ := 𝓢.tail_one
  refine ⟨2 * C, by positivity, fun N T s Λ T0 l n => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow T0 one_lt_two
  have s0 := n.nonneg T0.le
  have w := (n.anti (by positivity) lo).flow 𝓢.scales (t := 2 ^ (-a)) (by positivity) (by positivity)
  rw [zpow_neg_mul_zpow_self _ two_ne_zero] at w
  have le := (𝓢.hull_dyadic n.systems (-a) l).symm.trans_le (h _ _ _ (by positivity) w)
  rw [← le_div_iff₀' (by positivity)] at le
  rw [zpow_add_one₀ two_ne_zero] at hi
  calc _ ≤ _ := le
    _ = 2 * C * ((2 ^ a) ^ d / 2 + s / (2 ^ a * 2) * Λ) := by rw [zpow_neg, inv_pow]; field_simp
    _ ≤ _ := by gcongr; exact (half_le_self (by positivity)).trans (by gcongr)

theorem hull_le_of_bounded (x : H.Bounded 𝒰 N) (e : 0 < ε) : ∃ v > 0, ∀ Λ ≥ 0, 𝓢.hull N Λ ≤ v + ε * Λ := by
  obtain ⟨C, C0, h⟩ := 𝓢.tail
  obtain ⟨s, x⟩ := x
  obtain ⟨T, T0, big⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (C * s / ε))).exists
  exact ⟨C * T ^ d, by positivity, fun Λ (l : 0 ≤ Λ) => by linear_combination h N T s Λ T0 l (x T T0) + Λ * (div_le_comm₀ e T0).1 big⟩

theorem tendsto_hull_div (x : H.Bounded 𝒰 N) : Tendsto (fun Λ => 𝓢.hull N Λ / Λ) atTop (𝓝 0) := (nhds_basis_Icc_pos _).tendsto_right_iff.2 fun ε e => by
  obtain ⟨v, -, h⟩ := 𝓢.hull_le_of_bounded x (half_pos e)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (v / (ε / 2))] with Λ l big
  rw [div_le_iff₀ (half_pos e)] at big
  exact ⟨by linarith [div_nonneg (𝓢.hull_nonneg x.systems l.le) l.le], (div_le_iff₀ l).2 (by linarith [h Λ l.le])⟩

theorem exists_base_inv {α : Sort*} [Countable α] {N : α → I → Sys Ω} (h : ∀ a, Systems k 𝒰 (N a)) :
    ∃ P κ, (∀ a, 𝓢.IsBase P κ (N a)) ∧ ∀ n, (P n).Over k ⊤ ∧ ∃ m : ℕ, (P n).rank = (m : ℝ)⁻¹ := by
  obtain ⟨P, κ, inv, all⟩ := 𝓢.exists_base_le fun a : PLift α => N a.down
  refine ⟨P, κ, fun a => ?_, inv⟩
  obtain ⟨b, le⟩ := all ⟨a⟩ (h a)
  refine ⟨b.negligible, b.pos, b.over, b.eq, fun {Y σ c Λ} x sub share corank l => ?_⟩
  obtain rfl | σ0 := (ge_of_tendsto' share fun n => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)).eq_or_lt
  · refine (le_of_tendsto_of_tendsto (b.tendsto l) ((share.mul_const Λ).add corank) ?_).trans_eq (by simp)
    filter_upwards [sub, b.systems] with n s (o : (P n * N a n).Over k ⊤)
    have := b.pos n
    have := o.pos
    have c := s.cost_raw_le_size_sub_add_mul_rank (Λ := Λ * κ n) (by positivity)
    rw [o.raw_eq_rank_mul_hull] at c
    field_simp; linarith
  · simpa using ge_of_tendsto ((((𝓢.tendsto_hull_div x).mul_const Λ).const_add _).add_const c)
      ((eventually_gt_atTop 0).mono fun Λ' => le Y σ c Λ Λ' sub share corank σ0 l)

theorem exists_base {α : Sort*} [Countable α] {N : α → I → Sys Ω} (h : ∀ a, Systems k 𝒰 (N a)) : ∃ P κ, ∀ a, 𝓢.IsBase P κ (N a) :=
  have ⟨P, κ, b, _⟩ := 𝓢.exists_base_inv h; ⟨P, κ, b⟩

variable {𝓢}

theorem IsBase.mul_negligible (b : 𝓢.IsBase P κ (Z * N)) (z : H.Negligible 𝒰 Z) (x : Systems k 𝒰 N) : 𝓢.IsBase (P * Z) κ N :=
  ⟨b.negligible.mul z, b.pos, x, fun l => by rw [mul_assoc, b.eq l, 𝓢.hull_negligible z x l], fun w sub share corank l => by
    simp only [Pi.mul_apply, mul_assoc] at sub share corank
    exact 𝓢.hull_negligible z x l ▸ b.le (z.bounded.mul w) sub share corank l⟩

theorem IsBase.le_hull (b : 𝓢.IsBase P κ N) (x : H.Bounded 𝒰 N) (sub : ∀ᶠ n in 𝒰, (Y n).IsSub k (P n * N n))
    (share : Tendsto (fun n => (Y n).rank / (P n * N n).rank) 𝒰 (𝓝 σ))
    (corank : Tendsto (fun n => ((P n * N n).size - (Y n).size) / (P n * N n).rank / κ n) 𝒰 (𝓝 (𝓢.hull N Λ - Λ * σ))) (σ0 : 0 < σ) (l : 0 ≤ Λ) :
    Λ ≤ 𝓢.hull Y Λ := le_of_mul_le_mul_left (by linarith [b.le x sub share corank l]) σ0

end Grand.Count.Stable
