import Gln.GaussianModel.AllRanks.Chart.Cuts
import Gln.GaussianModel.AllRanks.Limit.Units

noncomputable section

namespace Grand.Tube

open Limit Filter Topology
open scoped SchwartzMap

variable {n : ℕ} {P ι κ : Type} [Places n P] {R r : ι → ℝ} {S S' : ι → Set P} {f g : ι → P → ℝ}

variable (R S f) in
def Multiplier : Prop := ∃ u : ι → P → ℝ, BoundedTame R u ∧ ∀ i, ∀ p ∈ S i, u i p = f i p

theorem _root_.Grand.Limit.BoundedTame.multiplier (h : BoundedTame R f) : Multiplier R S f := ⟨f, h, fun _ _ _ => rfl⟩

namespace Multiplier

theorem mono (h : Multiplier R S f) (l : ∀ i, S' i ⊆ S i) : Multiplier R S' f := h.imp fun _ h => ⟨h.1, fun i p m => h.2 i p (l i m)⟩

theorem reindex (h : Multiplier R S f) (e : κ → ι) {X : κ → ℝ} (l : Bounded X fun k => R (e k)) : Multiplier X (fun k => S (e k)) fun k => f (e k) :=
  let ⟨_, a, b⟩ := h; ⟨_, (a.comp e).trans l, fun _ => b _⟩

theorem sub : Multiplier R S f → Multiplier R S g → Multiplier R S fun i p => f i p - g i p :=
  fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sub c, fun i p m => congrArg₂ _ (b i p m) (d i p m)⟩

theorem mul (h : Multiplier R S f) (l : Bounded R r) : Multiplier R S fun i p => r i * f i p := let ⟨_, a, b⟩ := h; ⟨_, a.mul l, fun i p m => congrArg _ (b i p m)⟩

theorem bounded_fst : Bounded (fun x : ι × ℕ => big (R x.1) * big x.2) fun x => R x.1 :=
  Bounded.self.of_abs_le fun _ => (abs_le_big _).trans (le_mul_of_one_le_right (big_pos _).le (one_le_big _))

theorem bounded_snd : Bounded (fun x : ι × ℕ => big (R x.1) * big x.2) fun x => (x.2 : ℝ) :=
  Bounded.self.of_abs_le fun _ => (abs_le_big _).trans (le_mul_of_one_le_left (big_pos _).le (one_le_big _))

theorem of_limit {w : ι × ℕ → P → ℝ} (t : BoundedTame (fun x : ι × ℕ => big (R x.1) * big x.2) w)
    (h : ∀ K : ℕ, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i (m : ℕ), ∀ p ∈ S i, big m ^ K * |w (i, m) p - f i p| ≤ b i * majorant p) : Multiplier R S f := by
  choose b hb h using h
  let ε (i) (m : ℕ) := ⨅ K, |b K i| / big m ^ K
  have pos (i) (m K : ℕ) : 0 ≤ |b K i| / big m ^ K := div_nonneg (abs_nonneg _) (pow_pos (big_pos _) K).le
  have le (i) {m m' : ℕ} (l : m ≤ m') (K) : ε i m' ≤ |b K i| / big m ^ K := (ciInf_le ⟨0, Set.forall_mem_range.2 (pos i m')⟩ K).trans <| by
    have := big_pos m
    gcongr; exact max_le_max le_rfl (by simpa)
  have ε0 (i m) : 0 ≤ ε i m := le_ciInf (pos i m)
  have near {i p} (e : p ∈ S i) {m m' : ℕ} (l : m ≤ m') : |w (i, m') p - f i p| ≤ ε i m * majorant p :=
    (div_le_iff₀ (majorant_pos p)).1 <| le_trans (le_ciInf fun K => (div_le_div_iff₀ (majorant_pos p) (pow_pos (big_pos _) K)).2
      ((mul_comm ..).trans_le ((h K i m' p e).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (majorant_pos p).le)))) (le_ciInf (le i l))
  have bε : Bounded (fun x : ι × ℕ => big (R x.1) * big x.2) fun x => 2 * ε x.1 x.2 :=
    (Bounded.const 2).mul ((((hb 0).abs.comp _).trans bounded_fst).of_nonneg (fun _ => ε0 ..) fun x => by simpa using le x.1 (le_refl x.2) 0)
  obtain ⟨s, u⟩ := BoundedTame.tsum (R := R) (u := fun i m p => clip (2 * ε i m * majorant p) (w (i, m + 1) p - w (i, m) p)) counted_nat
    ((tame_majorant.bounded.mul bε).clip (((t.comp fun x : ι × ℕ => (x.1, x.2 + 1)).trans
      (bounded_fst.big.mul ((bounded_snd.add (.const 1)).congr (by simp)).big)).sub t))
    fun K => ⟨_, (Bounded.const 2).mul (hb K).abs, fun i m p => (abs_clip_le (mul_nonneg (mul_nonneg zero_le_two (ε0 i m)) (majorant_pos p).le)).trans
      (mul_le_mul_of_nonneg_right (by grw [le i le_rfl K, mul_div_assoc]) (majorant_pos p).le)⟩
  refine ⟨_, u.add ((t.comp (·, 0)).trans (Bounded.self.big.mul (.const (big (0 : ℕ))))), fun i p e => eq_sub_iff_add_eq.1 ?_⟩
  refine tendsto_nhds_unique ((s i).summable p).hasSum.tendsto_sum_nat (((tendsto_iff_norm_sub_tendsto_zero (f := fun m => w (i, m) p).2 ?_).sub_const _).congr fun m => ?_)
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun m => (le_div_iff₀' (big_pos m)).2 (by simpa using h 1 i m p e)) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_big _) tendsto_natCast_atTop_atTop)
  refine (Finset.sum_range_sub (fun m => w (i, m) p) m).symm.trans (Finset.sum_congr rfl fun m _ => (clamp_eq_self_of_abs_le ?_).symm)
  linarith [abs_sub_le (w (i, m + 1) p) (f i p) (w (i, m) p), abs_sub_comm (f i p) (w (i, m) p), near e (le_refl m), near e (m.le_add_right 1)]

theorem glue {v d : ι → P → ℝ} {w : ι × ℕ → P → ℝ} (hv : Multiplier R S v) (hd : BoundedTame R d) (near : ∀ i, ∀ p ∈ S i, |v i p - f i p| ≤ d i p)
    (hw : Multiplier (fun x : ι × ℕ => big (R x.1) * big x.2) (fun x => S x.1) w)
    (h : ∀ K : ℕ, ∃ b : ι → ℝ, Bounded R b ∧ ∀ i (m : ℕ), ∀ p ∈ S i, d i p ≠ 0 → big m ^ K * |w (i, m) p - f i p| ≤ b i * majorant p) : Multiplier R S f := by
  obtain ⟨v', hv, ev⟩ := hv
  obtain ⟨w', hw, ew⟩ := hw
  replace hv := (hv.comp Prod.fst).trans bounded_fst
  refine of_limit (hv.add (((hd.comp Prod.fst).trans bounded_fst).clip (hw.sub hv))) fun K => (h K).elim fun b ⟨a, h⟩ => ⟨_, a.abs, fun i m p e => ?_⟩
  have k := near i p e
  have o := majorant_pos p
  have y := big_pos m
  simp only [ev i p e, ew (i, m) p e]
  rcases eq_or_ne (d i p) 0 with z | z
  · rw [z, abs_nonpos_iff] at k
    rw [z, clamp_zero_left, add_zero, k, abs_zero, mul_zero]; positivity
  have := abs_clamp_sub_clamp_le (d i p) (d i p) (w (i, m) p - v i p) (f i p - v i p)
  rw [clamp_eq_self_of_abs_le ((abs_sub_comm ..).trans_le k), sub_sub_sub_cancel_right, sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_eq_add_sub, add_comm] at this
  grw [this, h i m p e z, ← le_abs_self]

end Multiplier

variable {N N' : ι → Window} {k : ι → ℤ} {a : ι → ℝ} (P) (hN : Bounded R fun i => ((N i).size : ℝ)) (hN' : Bounded R fun i => ((N' i).size : ℝ)) (hr : Bounded R r)
  (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (ha : Bounded R fun i => Real.exp (2 * |a i|))

include hN hN' hr

variable (n) in
theorem exists_omega_level : ∃ s : ι → ℝ, Bounded R s ∧ ∀ i, Omega (n := n) (N' i) (r i) ⊆ Omega (N i) (s i) := by
  obtain ⟨C, h⟩ := exists_omega_subset n
  exact ⟨_, ((hr.max (.const 2)).max (hN.max hN')).pow C, fun i => (Omega_mono (by simp)).trans (h _ _ _ (by simp) (by simp) (by simp))⟩

include hk ha

variable (n) in
theorem exists_reach : ∃ s : ι → ℝ, Bounded R s ∧ ∀ i, InReach n (N i) (s i) (k i) (a i) ∧ Omega (n := n) (N' i) (r i) ⊆ Omega (N i) (reach n (N i) (s i)) := by
  obtain ⟨s, b, h⟩ := exists_omega_level n hN hN' hr
  exact ⟨_, b.max (hk.max ha), fun i => ⟨⟨le_trans (by simp) le_reach, le_trans (by simp) le_reach⟩, (h i).trans (Omega_mono (le_trans (by simp) le_reach))⟩⟩

theorem multiplier_half {φ : ι → Test (Fin n) ℝ} (f : ∀ i, (N i).Fits (φ i)) (b : ∀ l, Bounded R fun i => (φ i).seminorm l) :
    Multiplier R (fun i => {p : P | chain p ∈ Omega (N' i) (r i)}) fun i p => half (exactCut (N i) (k i) (a i)) (φ i) (chain p) :=
  let ⟨_, s, h⟩ := exists_reach n hN hN' hr hk ha; ⟨_, (basic_basicCut hN s hk ha).bounded_half P f b, fun i _ m => (h i).1.half_eq ((h i).2 m) _⟩

theorem multiplier_hodge {φ : ι → 𝓢(Euc (Fin n), ℝ)} (b : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    Multiplier R (fun i => {p : P | chain p ∈ Omega (N' i) (r i)}) fun i p => hodge (exactCut (N i) (k i) (a i)) (φ i) (chain p) :=
  let ⟨_, s, h⟩ := exists_reach n hN hN' hr hk ha; ⟨_, (basic_basicCut hN s hk ha).bounded_hodge P b, fun i _ m => (h i).1.hodge_eq ((h i).2 m) _⟩

end Grand.Tube
