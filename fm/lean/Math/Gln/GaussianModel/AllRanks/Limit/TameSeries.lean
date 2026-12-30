import Gln.GaussianModel.AllRanks.Limit.TameDivisors
import Mathlib.Analysis.RCLike.Lemmas

namespace Grand.Limit

open RCLike

variable {P 𝕜 : Type} [Divisors P] [RCLike 𝕜] {ι J : Type*} {R : ι → ℝ} {S : J → ℝ}

theorem SizeLE.linear {u : P → 𝕜} {M : ℝ} (h : SizeLE u M) (l : 𝕜 →ₗ[ℝ] ℝ) : SizeLE (fun p => l (u p)) (‖l.toContinuousLinearMap‖ * M) := fun p =>
  (l.toContinuousLinearMap.le_opNorm_of_le (h p)).trans (mul_assoc ..).ge

theorem TameLE.of_sizeLE {u : P → ℝ} {k : ℕ} {M δ : ℝ} (h : TameLE (2 * k + 1) u M) (hM : 1 ≤ M) (hu : SizeLE u δ) :
    TameLE k u (M * δ ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹) := by
  rcases hu.nonneg.eq_or_lt with rfl | hδ
  · exact ((DominatedSizeLE.zero (by positivity)).tameLE k).congr fun p => by simpa [eq_comm] using hu p
  refine h.interpolate (by positivity) (hu.mono ?_)
  rw [Real.rpow_inv_natCast_pow hδ.le (by omega)]
  exact le_mul_of_one_le_left hδ.le hM

theorem BoundedTame.negligible {u : ι → P → 𝕜} (h : BoundedTame R u) (hn : NegligibleSize R u) (l : 𝕜 →ₗ[ℝ] ℝ) (k : ℕ) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, TameLE k (fun p => l (u i p)) (ε i) := by
  obtain ⟨M, a, o, b⟩ := (h.map l).exists_uniform (R := R) id (2 * k + 1)
  obtain ⟨ε, c, d⟩ := hn
  exact ⟨_, a.mul_negligible (((Bounded.const _).mul_negligible c).rpow (by positivity)), fun i => (b i).of_sizeLE (o i) ((d i).linear l)⟩

def SummableTame (u : J → P → 𝕜) : Prop := ∀ (l : 𝕜 →ₗ[ℝ] ℝ) (k : ℕ), ∃ M : J → ℝ, Summable M ∧ ∀ j, TameLE k (fun p => l (u j p)) (M j)

variable {u : J → P → 𝕜}

theorem BoundedTame.summableTame (h : BoundedTame S u) (hn : NegligibleSize S u) (hS : Counted S) : SummableTame u := fun l k =>
  let ⟨ε, a, b⟩ := h.negligible hn l k; ⟨ε, a.summable hS, b⟩

theorem SummableTame.each (h : SummableTame u) (j : J) : Tame (u j) := fun l k => let ⟨_, _, b⟩ := h l k; ⟨_, b j⟩

theorem SummableTame.summable (h : SummableTame u) (p : P) : Summable fun j => u j p := by
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : Summable fun j => l (u j p) := let ⟨_, a, b⟩ := h l 0; SizeLE.summable (fun j => (b j).sizeLE) (a.mul_left 2) p
  exact (((summable_ofReal 𝕜).2 (key reLm)).add (((summable_ofReal 𝕜).2 (key imLm)).mul_right I)).congr fun _ => re_add_im _

theorem SummableTame.map_tsum (h : SummableTame u) (l : 𝕜 →ₗ[ℝ] ℝ) (p : P) : ∑' j, l (u j p) = l (∑' j, u j p) :=
  (l.toContinuousLinearMap.map_tsum (h.summable p)).symm

theorem SummableTame.tame (h : SummableTame u) : Tame fun p => ∑' j, u j p := fun l k =>
  let ⟨_, a, b⟩ := h l k; ⟨_, (TameLE.tsum b a).congr (h.map_tsum l)⟩

theorem BoundedTame.tsum {u : ι → J → P → 𝕜} (hS : Counted S) (h : BoundedTame (fun x : ι × J => big (R x.1) * big (S x.2)) fun x => u x.1 x.2)
    (hs : ∀ K : ℕ, ∃ M : ι → ℝ, Bounded R M ∧ ∀ i j, SizeLE (u i j) (M i / big (S j) ^ K)) :
    (∀ i, SummableTame (u i)) ∧ BoundedTame R fun i p => ∑' j, u i j p := by
  obtain ⟨C, hC⟩ := hS
  have key (l : 𝕜 →ₗ[ℝ] ℝ) (k : ℕ) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i j, TameLE k (fun p => l (u i j p)) (M i * (big (S j) ^ C)⁻¹) := by
    obtain ⟨N, a, b⟩ := h l (2 * k + 1)
    obtain ⟨c, hc⟩ := a.exists_le
    obtain ⟨M, hM, s⟩ := hs ((c + C) * (2 * k + 1))
    refine ⟨fun i => max (big (R i) ^ c) (‖l.toContinuousLinearMap‖ * M i), by bounded, fun i j => ?_⟩
    have r := two_le_big (R i)
    have t := two_le_big (S j)
    have b' := (b (i, j)).mono (M' := max (big (R i) ^ c) (‖l.toContinuousLinearMap‖ * M i) * big (S j) ^ c) <| (hc _).trans <| by
      rw [big_eq (by nlinarith), mul_pow]; gcongr; exact le_max_left ..
    refine (b'.interpolate (inv_big_pow_pos (S j) (c + C)) (((s i j).linear l).mono ?_)).mono (le_of_eq ?_)
    · rw [inv_pow, ← pow_mul, ← mul_div_assoc, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_big _)))) (by positivity)
    · rw [pow_add]; field_simp
  have each (i) : SummableTame (u i) := fun l k => let ⟨M, _, b⟩ := key l k; ⟨_, hC.mul_left (M i), b i⟩
  refine ⟨each, fun l k => ?_⟩
  obtain ⟨M, a, b⟩ := key l k
  exact ⟨_, a.mul (.const (∑' j, (big (S j) ^ C)⁻¹)), fun i => ((TameLE.tsum (b i) (hC.mul_left _)).congr ((each i).map_tsum l)).mono tsum_mul_left.le⟩

end Grand.Limit
