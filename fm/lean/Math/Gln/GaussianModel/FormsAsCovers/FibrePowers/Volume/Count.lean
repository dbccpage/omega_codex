import Gln.GaussianModel.AllRanks.Volume.StableMultiplicities
import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Basic

noncomputable section
namespace FormsAsCovers.Powers.Smallness.Stable
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety MulOpposite Grand.Count Filter Topology
open Grand.Volume hiding tendsto_tail_mul exists_base_rep stableTail stableTail_eq stableTail_small counter tail_eq exists_base tendsto_small
open QuaternionForms
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {ε Λ : ℝ} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I}
  {W : I → Sys Ω} (𝓢 : 𝓣.Stable 𝒰 W) {X Y : I → Sys Ω} {M Z : I → Finset (Op Ω)} {κ : I → ℝ}

local notation "K" => Op k.lin

theorem tendsto_tail_mul (h : ∀ n, Rep k (X n) (M n)) (r : ∀ n, Rep k (Y n) (Z n)) (o : ∀ n, 1 ∈ Z n) (a : Apt M Z) (z : ∀ n, 0 < κ n)
    (b : Systems k 𝒰 X → 𝓣.IsBase 𝒰 𝓢.hull Y κ X) (p : 0 < Λ) : Tendsto (fun n => tail K (Λ * κ n) (M n * Z n)) 𝒰 (𝓝 (share k 𝒰 M * (𝓢.hull X Λ / Λ))) := by
  by_cases e : share k 𝒰 M = 0
  · rw [e, zero_mul]
    refine squeeze_zero (by simp) (fun n => ?_) (e ▸ tendsto_share k 𝒰 M)
    obtain ⟨_, m, d⟩ := exists_sample («K» := K) (M n * Z n).finite_toSet
    rw [← tail_one_mul (o n) (M n), tail_one_eq m d]; exact tail_le_norm d
  replace b := b (systems_of_share h e)
  refine ((tendsto_share k 𝒰 M).mul ((b.eq p.le ▸ tendsto_hullIn (b.negligible.systems.mul b.over) z p.le).div_const Λ)).congr fun n => ?_
  rw [((h n).mul (r n) (a.1 n)).tail_eq (mul_pos p (z n)), tail_one_mul (o n), mul_comm (X n), div_div, mul_comm Λ]; rfl

theorem exists_base_rep {α : Type} [Countable α] (X : α → I → Sys Ω) (M : α → I → Finset (Op Ω)) : ∃ (Y : I → Sys Ω) (κ : I → ℝ) (Z : I → Finset (Op Ω)),
    (∀ n, Rep k (Y n) (Z n)) ∧ (∀ n, 1 ∈ Z n) ∧ (∀ a, Apt (M a) Z) ∧ (∀ n, 0 < κ n) ∧ 𝓣.Negligible 𝒰 Y ∧ ∀ a, Systems k 𝒰 (X a) → 𝓣.IsBase 𝒰 𝓢.hull Y κ (X a) := by
  obtain ⟨Y, κ, rank, neg, pos, b⟩ := 𝓢.bases (Set.countable_range X)
  have key n : ∃ Z, Rep k (Y n) Z ∧ 1 ∈ Z ∧ ∀ a, Volume.Sep (M a n) Z := by
    obtain ⟨Z, r, o⟩ := exists_rep_of_rank (rank n).1 (rank n).2.choose_spec
    obtain ⟨g, h⟩ := exists_apart_copy ((↑) : Z → Op Ω) fun s : Σ a, M a n => s.2.1
    exact ⟨_, r.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, fun a s m => Finset.forall_mem_image.2 fun t n => (h.apply ⟨t, n⟩).symm.apply ⟨a, s, m⟩⟩
  choose Z r o a using key
  exact ⟨Y, κ, Z, r, o, fun _ => ⟨(a · _)⟩, pos, neg, fun a => b _ ⟨a, rfl⟩⟩

@[irreducible] def stableTail (M : I → Finset (Op Ω)) (Λ : ℝ) : ℝ := share k 𝒰 M * (𝓢.hull (fun n => (exists_sys k (M n)).choose) Λ / Λ)

theorem stableTail_eq (h : ∀ n, Rep k (X n) (M n)) (p : 0 < Λ) : stableTail 𝓢 M Λ = share k 𝒰 M * (𝓢.hull X Λ / Λ) := by
  obtain ⟨Y, κ, Z, r, o, a, z, -, b⟩ := exists_base_rep 𝓢 ![X, fun n => (exists_sys k (M n)).choose] fun _ => M
  unfold stableTail
  exact tendsto_nhds_unique (tendsto_tail_mul 𝓢 (fun n => (exists_sys k (M n)).choose_spec) r o (a 0) z (b 1) p) (tendsto_tail_mul 𝓢 h r o (a 0) z (b 0) p)

theorem stableTail_small (M) (p : 0 < Λ) (e : 0 < ε) : ∃ δ > 0, ∀ Y Z, (∀ n, Rep k (Y n) (Z n)) → 1 ≤ Z → 𝓣.Small 𝒰 δ Y →
    ∀ g : I → 𝔖, Apt M (g • Z) → stableTail 𝓢 (M * g • Z) Λ ≤ stableTail 𝓢 M Λ + ε := by
  choose X h using fun n => exists_sys k (M n)
  suffices ∃ δ > 0, ∀ Y, 𝓣.Small 𝒰 δ Y → share k 𝒰 M * (𝓢.hull (Y * X) Λ / Λ) ≤ share k 𝒰 M * (𝓢.hull X Λ / Λ) + ε from
    this.imp fun δ => .imp_right fun l Y Z r o w g a => by
      rw [stableTail_eq 𝓢 h p, stableTail_eq 𝓢 (X := X * Y) (M := M * g • Z) (fun n => (h n).mul ((r n).copy _) (a.1 n)) p, mul_comm X]
      simpa only [Volume.share, Pi.mul_apply, tail_one_mul (Finset.one_subset.1 (one_le_copy o g _))] using l Y w
  by_cases z : share k 𝒰 M = 0
  · exact ⟨1, by simp [z, e.le]⟩
  refine (𝓢.small (systems_of_share h z) p.le (mul_pos e p)).imp fun δ => .imp_right fun l Y w => ?_
  have := ge_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_nonneg
  grw [l Y w, add_div, mul_add, mul_div_cancel_right₀ _ p.ne', mul_le_of_le_one_left e.le (le_of_tendsto' (tendsto_share k 𝒰 M) fun _ => tail_le_one)]

variable [Unbounded (𝒰 : Filter I)]

def counter : Counter K (Op Ω) 𝒰 where
  tail := stableTail 𝓢
  Bounded M := (∀ n, tail K 1 (M n) = 1) ∧ Tendsto (stableTail 𝓢 M) atTop (𝓝 0)
  tight h := ((eventually_gt_atTop 0).and (h.2.eventually_lt_const one_pos)).exists
  bases {s} c := by
    have := c.to_subtype
    choose X h using fun (M : s) n => exists_sys k (M.1 n)
    obtain ⟨Y, κ, Z, r, o, a, z, neg, b⟩ := exists_base_rep 𝓢 X (↑)
    have one : 1 ≤ Z := fun n => Finset.one_subset.2 (o n)
    refine ⟨Z, κ, one, fun g M a Λ p => le_of_forall_pos_le_add fun ε e => let ⟨δ, q, l⟩ := stableTail_small 𝓢 M p e; l Y Z r one (neg δ q) g a,
      Subtype.forall'.2 fun M => ⟨⟨z, a M, fun p => stableTail_eq 𝓢 (h M) p ▸ tendsto_tail_mul 𝓢 (h M) r o (a M) z (b M) p⟩, ?_⟩⟩
    rintro ⟨u, w⟩ V c t
    replace w : Tendsto (fun Λ => 𝓢.hull (X M) Λ / Λ) atTop (𝓝 0) :=
      w.congr' ((eventually_gt_atTop 0).mono fun Λ p => by rw [stableTail_eq 𝓢 (h M) p, share_eq_one u, one_mul])
    obtain ⟨η, e, null⟩ := exists_null 𝒰
    have rep n := mul_comm (X M n) _ ▸ (h M n).mul (r n) ((a M).1 n)
    have mem n := (tail_one_mul (o n) _).trans (u n)
    choose X' T rep' sub le rank size using fun n => (rep n).exists_part (mem n) (V n) (mul_pos (e n) (z n))
    replace t := t.add (null.const_mul 2)
    replace size n : ((Y n * X M n).size - (X' n).size) / (Y n * X M n).rank / κ n ≤ corank K (M.1 n * Z n) (V n) / κ n + 2 * η n := by
      have := z n; grw [size n]; field_simp; rfl
    have lim := tendsto_limUnder_of_mem ((t.eventually_le_const (lt_add_one _)).mono fun n l => ⟨div_nonneg (div_nonneg
      ((sub_nonneg.2 (sub n).rank_le).trans (sub n).rank_sub_le) (Sys.rank_nonneg _)) (z n).le, (size n).trans l⟩)
    refine ⟨T, le, fun Λ p => ?_⟩
    rw [stableTail_eq 𝓢 (h M) p, stableTail_eq 𝓢 rep' p, share_eq_one u]
    grw [(b M (systems_of_share (h M) (by simp [share_eq_one u]))).le w (.of_forall sub) (by simpa only [rank] using tendsto_share k 𝒰 T) lim p.le, le_of_tendsto_of_tendsto' lim t size]
    exact le_of_eq (by ring)

theorem tail_eq (h : ∀ n, Rep k (X n) (M n)) (o : 1 ≤ M) (p : 0 < Λ) : Λ * (counter 𝓢).tail M Λ = 𝓢.hull X Λ := by
  simp [counter, stableTail_eq 𝓢 h p, share_eq_one (k := k) fun n => tail_one (Finset.one_subset.1 (o n)), mul_div_cancel₀ _ p.ne']

theorem exists_base {α : Type} [Countable α] (M : α → I → Finset (Op Ω)) : ∃ (Y : I → Sys Ω) (κ : I → ℝ) (Z : I → Finset (Op Ω)),
    (∀ n, Rep k (Y n) (Z n)) ∧ 1 ≤ Z ∧ 𝓣.Negligible 𝒰 Y ∧ ∀ a, Reads K 𝒰 (counter 𝓢).tail Z κ (M a) := by
  choose X h using fun a n => exists_sys k (M a n)
  obtain ⟨Y, κ, Z, r, o, a, z, neg, b⟩ := exists_base_rep 𝓢 X M
  exact ⟨Y, κ, Z, r, fun n => Finset.one_subset.2 (o n), neg, fun i =>
    ⟨z, a i, fun p => by simpa only [counter, stableTail_eq 𝓢 (h i) p] using tendsto_tail_mul 𝓢 (h i) r o (a i) z (b i) p⟩⟩

theorem tendsto_small {J : Type*} {l : Filter J} {Y : J → I → Sys Ω} {Z : J → I → Finset (Op Ω)} (r : ∀ j n, Rep k (Y j n) (Z j n)) (o : ∀ j, 1 ≤ Z j)
    (w : ∀ δ > 0, ∀ᶠ j in l, 𝓣.Small 𝒰 δ (Y j)) : Tendsto Z l (counter 𝓢).small :=
  (Counter.tendsto_small _).2 ⟨.of_forall o, fun M _ p _ e => let ⟨δ, q, h⟩ := stableTail_small 𝓢 M p e; (w δ q).mono fun j => h _ _ (r j) (o j)⟩

end FormsAsCovers.Powers.Smallness.Stable
