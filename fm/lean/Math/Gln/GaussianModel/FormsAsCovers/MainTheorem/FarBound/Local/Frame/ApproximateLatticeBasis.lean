import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.GenericRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ProportionalCut

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology Diagonal.Seeds
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

variable {K Ψ U ι : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [AddCommGroup U] [Module Ψᵐᵒᵖ U] [Fintype ι]

theorem exists_common_ker {γ : ℕ → K} {r : ℝ} (h : ∀ n, ‖γ n‖ ≤ r / 2 / 2 ^ n) : ∃ a : K, ‖1 - a‖ ≤ r ∧ ∀ n, γ n * a = 0 := by
  choose y e using OpField.regular (R := K)
  obtain ⟨p, zero, step⟩ : ∃ p : ℕ → K, p 0 = 1 ∧ ∀ n, p (n + 1) = p n - p n * y (γ n * p n) * (γ n * p n) :=
    ⟨fun n => n.rec 1 fun n p => p - p * y (γ n * p) * (γ n * p), rfl, fun _ => rfl⟩
  have near (n) : dist (p n) (p (n + 1)) ≤ r / 2 / 2 ^ n := by
    rw [dist_eq_norm, step, sub_sub_cancel]; exact (rank_mul_le_right ..).trans ((rank_mul_le_left ..).trans (h n))
  obtain ⟨a, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two near)
  refine ⟨a, by simpa [zero, dist_eq_norm] using dist_le_of_le_geometric_two_of_tendsto₀ near t,
    fun n => tendsto_nhds_unique (t.const_mul _) (tendsto_nhds_of_eventually_eq ?_)⟩
  filter_upwards [eventually_ge_atTop (n + 1)] with k l
  induction k, l using Nat.le_induction with
  | base => rw [step]; linear_combination (norm := noncomm_ring) -e (γ n * p n)
  | succ k _ ih => simp [step, mul_sub, ← mul_assoc, ih]

theorem exists_unit_near [Serves K Ψ] (Λ : Submodule Kᵐᵒᵖ Ψ) (h : 1 ≤ Rk (span Ψᵐᵒᵖ (Λ : Set Ψ)) ⊥) :
    ∃ b : Ψ, IsUnit b ∧ ∀ ε > 0, ∃ a, ‖1 - a‖ ≤ ε ∧ b * emb K Ψ a ∈ Λ := by
  have large {δ : ℝ} (p : 0 < δ) : ∃ z ∈ Λ, 1 - δ < ‖z‖ := by
    by_contra! no
    refine (h.trans ?_).not_gt (ENNReal.ofReal_lt_one.2 (sub_lt_self 1 p))
    rw [Submodule.span_eq_iSup_of_singleton_spans]
    refine gauge_biSup_le Rk fun A sub f => ?_
    obtain ⟨z, m, d⟩ := exists_sample K f
    exact (Rk.mono_left (iSup₂_le fun a i => (Submodule.span_singleton_le_iff_mem ..).2 (mem_img.2 (d a i)))).trans
      ((Rk_img z).trans_le (ENNReal.ofReal_le_ofReal (no z (span_le.2 sub m))))
  have step (n : ℕ) (z : Ψ) : ∃ w ∈ Λ, ∃ γ : K, ‖γ‖ ≤ 1 - ‖z‖ ∧ 1 - ‖z + w * emb K Ψ γ‖ ≤ 1 / 2 ^ (n + 1) := by
    obtain ⟨w, m, l⟩ := large (δ := 1 / 2 ^ (n + 1)) (by positivity)
    obtain ⟨c, small, u, e⟩ := exists_isUnit_add K w
    obtain ⟨γ, k, unit⟩ := exists_isUnit_add K (↑u⁻¹ * z)
    refine ⟨w, m, γ, by rwa [rank_unit_mul u⁻¹.isUnit] at k, ?_⟩
    have := isUnit_iff_rank.1 (u.isUnit.mul unit)
    rw [mul_add, Units.mul_inv_cancel_left, e, add_mul, ← add_assoc] at this
    linarith [norm_add_le (z + w * emb K Ψ γ) (emb K Ψ c * emb K Ψ γ), rank_mul_le_left (emb K Ψ c) (emb K Ψ γ), (emb K Ψ).rank_map c]
  choose w m γ small big using step
  obtain ⟨z, zero, step⟩ : ∃ z : ℕ → Ψ, z 0 = 0 ∧ ∀ n, z (n + 1) = z n + w n (z n) * emb K Ψ (γ n (z n)) :=
    ⟨fun n => n.rec 0 fun n z => z + w n z * emb K Ψ (γ n z), rfl, fun _ => rfl⟩
  have low : ∀ n, 1 - ‖z n‖ ≤ 1 / 2 ^ n := by rintro (_ | n); exacts [by simp, step n ▸ big ..]
  have mem (n) : z n ∈ Λ := n.rec (zero ▸ zero_mem _) fun n i => step n ▸ add_mem i (Λ.smul_mem (op _) (m ..))
  have lim : Tendsto (fun n : ℕ => (1 / 2 ^ n : ℝ)) atTop (𝓝 0) := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 1
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric_two (C := 2) (f := z) fun n => by
    grw [step, dist_self_add_right, rank_mul_le_right, OpHom.rank_map, small, low]; simp
  refine ⟨b, isUnit_iff_rank.2 ((rank_le_one b).antisymm (sub_nonpos.1 (le_of_tendsto_of_tendsto' (t.norm.const_sub 1) lim low))), fun ε p => ?_⟩
  obtain ⟨k, l⟩ := (lim.eventually_le_const (half_pos p)).exists
  obtain ⟨a, near, ker⟩ := exists_common_ker (γ := fun n => γ (n + k) (z (n + k))) (r := ε) fun n => by grw [small, low, ← l, div_div, pow_add, mul_comm]
  have same (n) : z (n + k) * emb K Ψ a = z k * emb K Ψ a := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.add_right_comm, step, add_mul, ih, mul_assoc, ← map_mul, ker]; simp
  refine ⟨a, near, ?_⟩
  rw [tendsto_nhds_unique ((((tendsto_add_atTop_iff_nat k).2 t).mul_const _).congr same) tendsto_const_nhds]
  exact Λ.smul_mem (op a) (mem k)

theorem exists_basis [Serves K Ψ] (sat : Saturated (⊥ : Submodule Ψᵐᵒᵖ U)) (X : ι → Submodule Ψᵐᵒᵖ U) (fg : ∀ i, (X i).FG) (sum : ∑ i, Rk (X i) ⊥ = 1)
    (Λ : ι → AddSubgroup U) (const : ∀ i a, ∀ ξ ∈ Λ i, op (emb K Ψ a) • ξ ∈ Λ i) (sub : ∀ i, ∀ ξ ∈ Λ i, ξ ∈ X i) (dense : ∀ i, Rk (X i) (span Ψᵐᵒᵖ (Λ i)) = 0) :
    ∃ (β : ι → U) (π : (ι → U) →ₗ[Ψᵐᵒᵖ] Ψ), π β = 1 ∧ Ψᵐᵒᵖ ∙ β = .pi univ X ∧ ∀ ε > 0, ∃ a, ‖1 - a‖ ≤ ε ∧ ∀ i, op (emb K Ψ a) • β i ∈ Λ i := by
  classical
  have rank (X : ι → Submodule Ψᵐᵒᵖ U) : Rk (.pi univ X) ⊥ = ∑ i, Rk (X i) ⊥ := by rw [← Submodule.pi_univ_bot, Rk.pi]
  obtain ⟨x, e⟩ := exists_eq_span (Submodule.fg_pi fg) (LinearMap.iInf_ker_proj (R := Ψᵐᵒᵖ) (φ := fun _ : ι => U) ▸ .iInf fun _ => sat.comap _) ((rank X).trans sum).le
  obtain ⟨π, -, l⟩ := exists_functional (Φ := Ψ) x ⊥
  rw [← e, rank, sum, ENNReal.one_le_ofReal] at l
  obtain ⟨u, k⟩ := isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm l)
  let σ : Ψ →ₗ[Ψᵐᵒᵖ] ι → U := ⟨⟨fun y => op (↑u⁻¹ * y) • x, by simp [mul_add, add_smul]⟩, by simp [mul_smul]⟩
  have inv {ξ : ι → U} (m : ∀ i, ξ i ∈ Λ i) : σ (π ξ) = ξ := by
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.1 (e.le fun i _ => sub i _ (m i))
    rw [LinearMap.map_smul, LinearMap.map_smul, ← k]; exact congrArg _ (show op (↑u⁻¹ * ↑u : Ψ) • x = x by rw [u.inv_mul, MulOpposite.op_one, one_smul])
  let L : Submodule Kᵐᵒᵖ Ψ := ⟨((AddSubgroup.pi univ Λ).comap σ.toAddMonoidHom).toAddSubmonoid, fun a y m i _ =>
    show σ (op (emb K Ψ a.unop) • y) i ∈ Λ i from σ.map_smul _ y ▸ const i _ _ (m i trivial)⟩
  obtain ⟨_, ⟨b, rfl⟩, near⟩ := exists_unit_near L <| by
    grw [← sum, ← Rk.map_le σ, Submodule.map_bot, Finset.sum_le_sum fun i _ => Rk.triangle (X i) (span Ψᵐᵒᵖ (Λ i)) ⊥]
    simp only [dense, zero_add, ← rank, ← Submodule.iSup_map_single]
    refine Rk.mono_left (iSup_le fun i => (Submodule.map_span_le ..).2 fun ξ m => ?_)
    have this (j) : (Pi.single i ξ : ι → U) j ∈ Λ j := by rcases eq_or_ne j i with rfl | n; exacts [by simpa, by simp [n]]
    exact ⟨π (Pi.single i ξ), subset_span fun j _ => show σ _ j ∈ _ from (inv this).symm ▸ this j, inv this⟩
  refine ⟨σ b, (↑b⁻¹ : Ψ) • π, by simp [σ, ← k, mul_assoc], e ▸ Submodule.span_singleton_smul_eq (u⁻¹ * b).isUnit.op x, fun ε p => (near ε p).imp fun a h => ⟨h.1, fun i => ?_⟩⟩
  rw [← Pi.smul_apply, ← map_smul]; exact h.2 i trivial

namespace Degrees

variable (B : Degrees K Ψ) {Λ Λ' : Set U} {L : Set Ψ}

def IsSharp (Λ : Set U) : Prop := ∀ ε > 0, ∃ c, ∀ t ⊆ Λ, t.Finite → ∃ (n : ℕ) (u : Fin n → U) (e : Fin n → K), .ofReal (∑ j, ‖e j‖) ≤ Rk (span Ψᵐᵒᵖ t) ⊥ + ε ∧
  ∀ ξ ∈ t, ∃ x : Fin n → Ψ, (∀ j, x j ∈ B.sec c) ∧ ξ = ∑ j, op (emb K Ψ (e j) * x j) • u j

theorem one_mem (c) : 1 ∈ B.sec c := by simpa using B.const c 1

theorem sec_mono : Monotone B.sec := monotone_nat_of_le_succ fun _ x m => mul_one x ▸ B.mul m (B.one_mem 1)

variable {B}

theorem IsSharp.mono (h : B.IsSharp Λ) (l : Λ' ⊆ Λ) : B.IsSharp Λ' := fun ε p => (h ε p).imp fun _ h t k => h t (k.trans l)

theorem IsTame.of_copy (h : B.IsTame L) (g : 𝔖) {L'} (l : ∀ x ∈ L', g⁻¹ • x ∈ L) : B.IsTame L' := fun e p => (h e p).imp fun c k R N _ _ _ G φ Z => by
  refine le_trans (G.mono_left ?_) ((k G (φ.comp (MulSemiringAction.toRingHom 𝔖 Ψ g)) Z).trans (mul_le_mul' le_rfl (G.mono_left ?_)))
  · exact times_le.2 fun x m v i => by simpa using mem_times (φ := φ.comp (MulSemiringAction.toRingHom 𝔖 Ψ g)) (l x m) i
  · exact times_le.2 fun x m v i => mem_times (φ := φ) (B.copy g m) i

theorem isTame_of_sharp {Λ : ι → Set U} (h : ∀ i, B.IsSharp (Λ i)) (sum : ∑ i, Rk (span Ψᵐᵒᵖ (Λ i)) ⊥ ≤ 1) (π : (ι → U) →ₗ[Ψᵐᵒᵖ] Ψ) :
    B.IsTame {x | ∀ ε > 0, ∃ a, ‖1 - a‖ ≤ ε ∧ x * emb K Ψ a ∈ π '' univ.pi Λ} := fun e p => by
  classical
  obtain ⟨ε, pos, small⟩ := ENNReal.exists_pos_sum_of_countable' (tsub_pos_of_lt p).ne' ι
  choose c h using fun i => h i _ (pos i)
  refine ⟨Finset.univ.sup c, fun R N _ _ _ G φ Z => ?_⟩
  set Y := times φ (B.sec (Finset.univ.sup c)) Z
  by_cases fin : G Y ⊥ = ∞
  · rw [fin, ENNReal.mul_top (zero_lt_one.trans p).ne']; exact le_top
  have full : IsFull K φ ∅ Y := fun x _ => times_le.1 (times_times fun _ m _ i => by simpa using B.mul (a := 0) m i) _ (B.const 0 x)
  have cut (x a) : G ((Y.map (φ (emb K Ψ a))).map (φ x)) ⊥ ≤ .ofReal ‖a‖ * G Y ⊥ := by
    have le : Y.map (φ (emb K Ψ a)) ≤ Y := Submodule.map_le_iff_le_comap.2 fun _ => full.mem a
    grw [G.map_left, G.anti_right bot_le, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top fin (G.mono_left le))]
    rw [← Gauge.real, full.rank_const fin, mul_comm, ENNReal.ofReal_mul (norm_nonneg a), Gauge.real, ENNReal.ofReal_toReal fin]
  let W (i) := ⨆ ξ ∈ Λ i, Z.map (φ (π (Pi.single i ξ)))
  have bound (i) : G (W i) ⊥ ≤ (Rk (span Ψᵐᵒᵖ (Λ i)) ⊥ + ε i) * G Y ⊥ := gauge_biSup_le G fun t sub f => by
    obtain ⟨n, u, a, l, k⟩ := h i t sub f
    grw [← Submodule.span_mono sub, ← l, ENNReal.ofReal_sum_of_nonneg (by simp), Finset.sum_mul, ← Finset.sum_le_sum fun j _ => cut (π (Pi.single i (u j))) (a j), ← G.iSup_le_sum]
    refine G.mono_left (iSup₂_le fun ξ m => Submodule.map_le_iff_le_comap.2 fun v z => ?_)
    obtain ⟨x, mem, rfl⟩ := k ξ m
    rw [Submodule.mem_comap, ← LinearMap.single_apply Ψᵐᵒᵖ, map_sum, map_sum, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem_iSup fun j => ⟨_, ⟨_, mem_times (B.sec_mono (Finset.le_sup (Finset.mem_univ i)) (mem j)) z, rfl⟩, by rw [LinearMap.map_smul, LinearMap.map_smul]; simp⟩
  refine (G.triangle _ (⨆ i, W i) _).trans ((add_le_add (b := 0) (le_of_eq ?_) ?_).trans (zero_add _).le)
  · refine G.iSup_eq_zero.2 fun x => G.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 ?_
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := (.ofReal · * G Y ⊥)) (tendsto_nhdsWithin_of_tendsto_nhds ?_) (eventually_nhdsWithin_of_forall fun δ p => ?_)
    · simpa using ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (.inr fin)
    obtain ⟨a, l, ξ, m, eq⟩ := m δ p
    grw [← l, ← cut x, ← G.anti_right (bot_le (a := ⨆ i, W i)), ← G.self_sup (Submodule.map _ (Y.map _))]
    refine G.mono_left (Submodule.map_le_iff_le_comap.2 fun v z => Submodule.mem_sup.2 ⟨φ (π ξ) v, ?_, _, ⟨_, ⟨v, le_times (B.one_mem _) z, rfl⟩, rfl⟩, by simp [eq]⟩)
    rw [← Finset.univ_sum_single ξ, map_sum, map_sum, LinearMap.sum_apply]
    exact Submodule.sum_mem_iSup fun i => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (m i trivial) ⟨v, z, rfl⟩)
  · rw [tsum_fintype] at small
    grw [G.iSup_le_sum, Finset.sum_le_sum fun i _ => bound i, ← Finset.sum_mul, Finset.sum_add_distrib, sum, small, add_tsub_cancel_of_le p.le]

end Degrees

end FormsAsCovers.Summit.Far
