import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.PowerSumLimits

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

theorem tendsto_logApprox_and_powerSum (hC : PadicLogLimitConverges) (hA : PadicLogLimitAdditive) (l : ℕ) [Fact l.Prime] (B : Multiset (PadicAlgCl l))
    (e : ℕ) (hB : ∀ b ∈ B, ‖b ^ e - 1‖ < 1) : ∃ v : PadicAlgCl l,
      ‖B.prod ^ e - 1‖ < 1 ∧ Tendsto (padicLogApproxSeq l (B.prod ^ e)) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => (ps B (e * l ^ n) - B.card) / (l : PadicAlgCl l) ^ n) atTop (𝓝 v) := by
  let L : PadicAlgCl l → PadicAlgCl l := fun x =>
    if h : ‖x - 1‖ < 1 then Classical.choose (hC l x h) else 0
  have hLt : ∀ x, ‖x - 1‖ < 1 → Tendsto (padicLogApproxSeq l x) atTop (𝓝 (L x)) := fun x h => by
    simp only [L, dif_pos h]
    exact Classical.choose_spec (hC l x h)
  have hS' : ∀ b ∈ B.map (fun b => b ^ e), ‖b - 1‖ < 1 := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
    exact hB c hc
  obtain ⟨h1, h2, h3⟩ := tendsto_padicLogApproxSeq_prod_and_powerSum hA l L _ hS' fun b hb => hLt b (hS' b hb)
  rw [Multiset.prod_map_pow, Multiset.map_id'] at h1 h2
  refine ⟨_, h1, h2, h3.congr fun n => ?_⟩
  rw [powerSum_map_pow₂, Multiset.card_map]

theorem lcAlg (hC : PadicLogLimitConverges) (hA : PadicLogLimitAdditive) (hR : PadicLogLimitRootOfUnity) (l : ℕ) [Fact l.Prime] {ι : Type}
    [Fintype ι] (c : ι → PadicAlgCl l) (idx : ι → ℕ) (Bp Bm : ι → Multiset (PadicAlgCl l))
    (ε : PadicAlgCl l) (e : ℕ)
    (hgood : ∀ r, ∀ b ∈ Bp r + Bm r, ‖b ^ e - 1‖ < 1)
    (hroot : ∀ r, ∃ k, 0 < k ∧ ((Bp r).prod / ((Bm r).prod * ε ^ idx r)) ^ k = 1)
    (Bp0 Bm0 : Multiset (PadicAlgCl l)) (hgood0 : ∀ b ∈ Bp0 + Bm0, ‖b ^ e - 1‖ < 1)
    (hroot0 : ∃ k, 0 < k ∧ (Bp0.prod / (Bm0.prod * ε ^ 1)) ^ k = 1)
    (hsum : ∑ r, c r * (idx r : PadicAlgCl l) = 0) (cc : ℤ)
    (hcard : ∀ r, ((Bp r).card : ℤ) - (Bm r).card = idx r * cc) :
    Tendsto (fun n : ℕ => (∑ r, c r * (ps (Bm r) (e * l ^ n) - ps (Bp r) (e * l ^ n))) /
      (l : PadicAlgCl l) ^ n) atTop (𝓝 0) := by
  have hl0 : (l : PadicAlgCl l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have gp : ∀ r, ∀ b ∈ Bp r, ‖b ^ e - 1‖ < 1 := fun r b hb => hgood r b (by simp [hb])
  have gm : ∀ r, ∀ b ∈ Bm r, ‖b ^ e - 1‖ < 1 := fun r b hb => hgood r b (by simp [hb])
  choose vP hPn hPl hPs using fun r => tendsto_logApprox_and_powerSum hC hA l (Bp r) e (gp r)
  choose vM hMn hMl hMs using fun r => tendsto_logApprox_and_powerSum hC hA l (Bm r) e (gm r)
  obtain ⟨vP0, hP0n, hP0l, -⟩ := tendsto_logApprox_and_powerSum hC hA l Bp0 e fun b hb => hgood0 b (by simp [hb])
  obtain ⟨vM0, hM0n, hM0l, -⟩ := tendsto_logApprox_and_powerSum hC hA l Bm0 e fun b hb => hgood0 b (by simp [hb])
  have hsplit : ∀ (X Y : Multiset (PadicAlgCl l)) (j : ℕ), (∃ k, 0 < k ∧
      (X.prod / (Y.prod * ε ^ j)) ^ k = 1) → ∃ ζ : PadicAlgCl l, ∃ k, 0 < k ∧ ζ ^ k = 1 ∧
      X.prod ^ e = ζ * Y.prod ^ e * (ε ^ e) ^ j := by
    intro X Y j ⟨k, hk, hx⟩
    have hne : Y.prod * ε ^ j ≠ 0 := by
      intro h0; rw [h0, div_zero, zero_pow hk.ne'] at hx; exact zero_ne_one hx
    refine ⟨(X.prod / (Y.prod * ε ^ j)) ^ e, k, hk, by rw [← pow_mul, Nat.mul_comm e k, pow_mul, hx, one_pow], ?_⟩
    conv_lhs => rw [← div_mul_cancel₀ X.prod hne]
    ring
  obtain ⟨ζ0, k0, hk0, hζ0, e0⟩ := hsplit Bp0 Bm0 1 hroot0
  rw [pow_one] at e0
  have hrel : ∀ r, vP r - vM r = (idx r : PadicAlgCl l) * (vP0 - vM0) := by
    intro r
    obtain ⟨ζ, k, hk, hζ, er⟩ := hsplit (Bp r) (Bm r) (idx r) (hroot r)
    exact lim_rel hA hR l _ _ _ _ (ε ^ e) (idx r) _ _ _ _ (hPn r) (hMn r) hP0n hM0n
      (hPl r) (hMl r) hP0l hM0l ζ ζ0 k k0 hk hk0 hζ hζ0 er e0
  have hlim : Tendsto (fun n : ℕ => ∑ r, c r * ((ps (Bm r) (e * l ^ n) - (Bm r).card) /
      (l : PadicAlgCl l) ^ n - (ps (Bp r) (e * l ^ n) - (Bp r).card) / (l : PadicAlgCl l) ^ n))
      atTop (𝓝 (∑ r, c r * (vM r - vP r))) :=
    tendsto_finsetSum _ fun r _ => ((hMs r).sub (hPs r)).const_mul (c r)
  have hzero : ∑ r, c r * (vM r - vP r) = 0 := by
    have : ∀ r, c r * (vM r - vP r) = -(vP0 - vM0) * (c r * (idx r : PadicAlgCl l)) := by
      intro r; have := hrel r; linear_combination (-(c r)) * this
    rw [Finset.sum_congr rfl fun r _ => this r, ← Finset.mul_sum, hsum, mul_zero]
  rw [hzero] at hlim
  refine hlim.congr fun n => ?_
  have hcs : ∑ r, c r * (((Bm r).card : PadicAlgCl l) - (Bp r).card) = 0 := by
    have : ∀ r, c r * (((Bm r).card : PadicAlgCl l) - (Bp r).card) =
        -(cc : PadicAlgCl l) * (c r * (idx r : PadicAlgCl l)) := by
      intro r
      have h := hcard r
      have h' : ((Bp r).card : PadicAlgCl l) - (Bm r).card = (idx r : PadicAlgCl l) * cc := by
        exact_mod_cast h
      linear_combination (-(c r)) * h'
    rw [Finset.sum_congr rfl fun r _ => this r, ← Finset.mul_sum, hsum, mul_zero]
  have : (∑ r, c r * (ps (Bm r) (e * l ^ n) - ps (Bp r) (e * l ^ n))) =
      (∑ r, c r * ((ps (Bm r) (e * l ^ n) - (Bm r).card) - (ps (Bp r) (e * l ^ n) - (Bp r).card))) +
      ∑ r, c r * (((Bm r).card : PadicAlgCl l) - (Bp r).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [this, hcs, add_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  field_simp

end FunctionFieldLFunctionRoots
end G
end PadicSections
