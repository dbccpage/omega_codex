import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoPointCount.Trace

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace ArtinSchreierTraceKernel

open AdditiveCharTraceCharTwo

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]

lemma fiber (a₀ : F) :
    Finset.univ.filter (fun a : F => a ^ 2 + a = a₀ ^ 2 + a₀) = {a₀, a₀ + 1} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · intro h
    have : (a + a₀) * (a + a₀ + 1) = 0 := by linear_combination h + (a * a₀ + a₀ ^ 2 + a₀) * h2
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1 - a₀ * h2
    · right; linear_combination h1 - (a₀ + 1) * h2
  · rintro (rfl | rfl)
    · rfl
    · linear_combination (a₀ + 1) * h2

lemma image_card (hq : Fintype.card F = 64) :
    (Finset.univ.image fun a : F => a ^ 2 + a).card = 32 := by
  have h := Finset.card_eq_sum_card_image (fun a : F => a ^ 2 + a) Finset.univ
  have e : ∀ y ∈ Finset.univ.image (fun a : F => a ^ 2 + a),
      (Finset.univ.filter fun a : F => a ^ 2 + a = y).card = 2 := by
    intro y hy
    obtain ⟨a₀, -, rfl⟩ := Finset.mem_image.mp hy
    rw [fiber, Finset.card_pair]
    intro h1
    have : (1 : F) = 0 := by linear_combination -h1
    exact one_ne_zero this
  rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, Finset.card_univ, hq] at h
  omega

def trPoly (F : Type) [Field F] : F[X] := ∑ k ∈ Finset.range 6, X ^ (2 ^ k)

omit [Fintype F] [CharP F 2] [DecidableEq F] in
lemma trPoly_ne : trPoly F ≠ 0 := by
  intro h
  have := congrArg (fun p => p.coeff 1) h
  simp [trPoly, Finset.sum_range_succ, coeff_X_pow] at this

omit [Fintype F] [CharP F 2] [DecidableEq F] in
lemma trPoly_deg : (trPoly F).natDegree ≤ 32 := by
  unfold trPoly
  refine natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  rw [natDegree_X_pow]
  have : k ≤ 5 := by simp at hk; omega
  calc 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) this
    _ = 32 := by norm_num

omit [Fintype F] [CharP F 2] [DecidableEq F] in
lemma trPoly_eval (v : F) : (trPoly F).eval v = tr v := by
  simp [trPoly, tr, eval_finset_sum]

lemma ker_card : (Finset.univ.filter fun v : F => tr v = 0).card ≤ 32 := by
  calc (Finset.univ.filter fun v : F => tr v = 0).card ≤ (trPoly F).roots.toFinset.card := by
        refine Finset.card_le_card (fun v hv => ?_)
        rw [Finset.mem_filter] at hv
        rw [Multiset.mem_toFinset, mem_roots trPoly_ne, IsRoot, trPoly_eval]
        exact hv.2
    _ ≤ (trPoly F).roots.card := Multiset.toFinset_card_le _
    _ ≤ (trPoly F).natDegree := card_roots' _
    _ ≤ 32 := trPoly_deg

lemma ker_eq (hq : Fintype.card F = 64) (v : F) (hv : tr v = 0) : ∃ a : F, a ^ 2 + a = v := by
  have hsub : (Finset.univ.image fun a : F => a ^ 2 + a) ⊆
      Finset.univ.filter fun v : F => tr v = 0 := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    simp [tr_as hq a]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [image_card hq]; exact ker_card)
  have : v ∈ Finset.univ.image fun a : F => a ^ 2 + a := by
    rw [heq]; simp [hv]
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp this
  exact ⟨a, ha⟩

theorem psi_eq (hq : Fintype.card F = 64) {ψ : F → AlgebraicClosure ℚ} (hψ : IsTraceAddChar 2 ψ) (v : F) :
    ψ v = if tr v = 0 then 1 else -1 := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hk : ∀ w : F, tr w = 0 → ψ w = 1 := by
    intro w hw
    obtain ⟨a, rfl⟩ := ker_eq hq w hw
    exact AdditiveCharTraceCharTwo.psi_as hψ h2 a
  split_ifs with hv
  · exact hk v hv
  obtain ⟨h0, hadd, ⟨c, hc⟩, -⟩ := id hψ
  have hc1 : tr c = 1 := (tr_01 hq c).resolve_left (fun h => hc (hk c h))
  have hv1 : tr v = 1 := (tr_01 hq v).resolve_left hv
  have hvc : ψ (v + c) = 1 := hk _ (by rw [tr_add, hv1, hc1]; exact CharTwo.add_self_eq_zero 1)
  have hcc : ψ c * ψ c = 1 := by
    rw [← hadd, show c + c = 0 by linear_combination c * h2, h0]
  have hcm : ψ c = -1 := by
    have : (ψ c - 1) * (ψ c + 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hc
    · linear_combination h
  rw [hadd, hcm] at hvc
  linear_combination -hvc

end ArtinSchreierTraceKernel
end G
end PadicSections
