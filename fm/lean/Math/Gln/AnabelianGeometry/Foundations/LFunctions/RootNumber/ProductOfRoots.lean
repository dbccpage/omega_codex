import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Statement
import Gln.AnabelianGeometry.Foundations.LocalFields.LAdicLogarithm.Convergence
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Filter Topology

def padicLogApproxSeq (l : ℕ) [Fact l.Prime] (x : PadicAlgCl l) (n : ℕ) : PadicAlgCl l :=
  (x ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n

theorem padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ (l : ℕ) [Fact l.Prime] {x : PadicAlgCl l} (hx : ‖x - 1‖ < 1) :
    ‖x‖ = 1 := by
  have h1 : ‖x‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (x - 1) (1 : PadicAlgCl l)
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le hx.le le_rfl)
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have := IsUltrametricDist.norm_add_le_max (1 - x) x
  simp only [sub_add_cancel, norm_one] at this
  rw [norm_sub_rev] at this
  exact absurd (this.trans_lt (max_lt hx h)) (lt_irrefl 1)

theorem padicAlgCl_norm_mul_sub_one_lt (l : ℕ) [Fact l.Prime] {x y : PadicAlgCl l} (hx : ‖x - 1‖ < 1)
    (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have hx1 := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hx
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hx)
  rw [norm_mul, hx1, one_mul]
  exact hy

theorem tendsto_padicLogApproxSeq_prod_and_powerSum (hA : PadicLogLimitAdditive) (l : ℕ) [Fact l.Prime] (L : PadicAlgCl l → PadicAlgCl l)
    (S : Multiset (PadicAlgCl l)) (hS : ∀ b ∈ S, ‖b - 1‖ < 1)
    (hL : ∀ b ∈ S, Tendsto (padicLogApproxSeq l b) atTop (𝓝 (L b))) :
    ‖S.prod - 1‖ < 1 ∧ Tendsto (padicLogApproxSeq l S.prod) atTop (𝓝 (S.map L).sum) ∧
      Tendsto (fun n : ℕ => (ps S (l ^ n) - S.card) / (l : PadicAlgCl l) ^ n) atTop
        (𝓝 (S.map L).sum) := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
      refine tendsto_const_nhds.congr fun n => ?_
      simp [padicLogApproxSeq]
    · refine tendsto_const_nhds.congr fun n => ?_
      simp [ps]
  | cons a S ih =>
    have ha : ‖a - 1‖ < 1 := hS a (Multiset.mem_cons_self a S)
    obtain ⟨h1, h2, h3⟩ := ih (fun b hb => hS b (Multiset.mem_cons_of_mem hb))
      (fun b hb => hL b (Multiset.mem_cons_of_mem hb))
    have hLa := hL a (Multiset.mem_cons_self a S)
    refine ⟨by rw [Multiset.prod_cons]; exact padicAlgCl_norm_mul_sub_one_lt l ha h1, ?_, ?_⟩
    · rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
      exact hA l a S.prod (L a) _ ha h1 hLa h2
    · rw [Multiset.map_cons, Multiset.sum_cons]
      refine (hLa.add h3).congr fun n => ?_
      simp only [padicLogApproxSeq, ps, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast
      ring

theorem powerSum_map_pow₂ (l : ℕ) [Fact l.Prime] (S : Multiset (PadicAlgCl l)) (e m : ℕ) :
    ps (S.map fun b => b ^ e) m = ps S (e * m) := by
  simp only [ps, Multiset.map_map, Function.comp_def, pow_mul]

theorem padicAlgCl_norm_multiset_prod_eq_one (l : ℕ) [Fact l.Prime] (S : Multiset (PadicAlgCl l))
    (hS : ∀ b ∈ S, ‖b‖ = 1) : ‖S.prod‖ = 1 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    rw [Multiset.prod_cons, norm_mul, hS a (Multiset.mem_cons_self a S),
      ih fun b hb => hS b (Multiset.mem_cons_of_mem hb), one_mul]

theorem prod_roots_eq_epsilon_sq (hC : PadicLogLimitConverges) (hA : PadicLogLimitAdditive) (hI : PadicLogLimitInjective) (l : ℕ) [Fact l.Prime]
    (A Bp Bm : Multiset (PadicAlgCl l)) (ep : PadicAlgCl l) (e : ℕ) (he : 1 ≤ e)
    (hr : ∀ b ∈ A + Bp + Bm, ‖b ^ e - 1‖ < 1) (hn : ∀ b ∈ Bp + Bm, ‖b‖ = 1)
    (hcard : (A.card : ℤ) + 2 * Bm.card = 2 * Bp.card)
    (hpm : Bp.prod = ep * Bm.prod ∨ Bp.prod = -(ep * Bm.prod))
    (hcong : ‖A.prod - ep ^ 2‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2)
    (hlim : Tendsto (fun n : ℕ => (-ps A (e * l ^ n) - 2 * (ps Bm (e * l ^ n) - ps Bp (e * l ^ n))) /
        (l : PadicAlgCl l) ^ n) atTop (𝓝 0)) :
    A.prod = ep ^ 2 := by
  classical
  let L : PadicAlgCl l → PadicAlgCl l := fun x =>
    if h : ‖x - 1‖ < 1 then Classical.choose (hC l x h) else 0
  have hLt : ∀ x, ‖x - 1‖ < 1 → Tendsto (padicLogApproxSeq l x) atTop (𝓝 (L x)) := fun x h => by
    simp only [L, dif_pos h]
    exact Classical.choose_spec (hC l x h)
  have hl1 : ‖(l : PadicAlgCl l)‖ < 1 := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  have key : ∀ S : Multiset (PadicAlgCl l), (∀ b ∈ S, ‖b ^ e - 1‖ < 1) →
      ‖(S.map fun b => b ^ e).prod - 1‖ < 1 ∧
      Tendsto (padicLogApproxSeq l (S.map fun b => b ^ e).prod) atTop
        (𝓝 ((S.map fun b => b ^ e).map L).sum) ∧
      Tendsto (fun n : ℕ => (ps S (e * l ^ n) - S.card) / (l : PadicAlgCl l) ^ n) atTop
        (𝓝 ((S.map fun b => b ^ e).map L).sum) := by
    intro S hS
    have hS' : ∀ b ∈ S.map (fun b => b ^ e), ‖b - 1‖ < 1 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      exact hS c hc
    obtain ⟨h1, h2, h3⟩ := tendsto_padicLogApproxSeq_prod_and_powerSum hA l L _ hS' fun b hb => hLt b (hS' b hb)
    refine ⟨h1, h2, h3.congr fun n => ?_⟩
    rw [powerSum_map_pow₂, Multiset.card_map]
  have hrA : ∀ b ∈ A, ‖b ^ e - 1‖ < 1 := fun b hb => hr b (by simp [hb])
  have hrP : ∀ b ∈ Bp, ‖b ^ e - 1‖ < 1 := fun b hb => hr b (by simp [hb])
  have hrM : ∀ b ∈ Bm, ‖b ^ e - 1‖ < 1 := fun b hb => hr b (by simp [hb])
  obtain ⟨aA, bA, cA⟩ := key A hrA
  obtain ⟨aP, bP, cP⟩ := key Bp hrP
  obtain ⟨aM, bM, cM⟩ := key Bm hrM
  set LA := ((A.map fun b => b ^ e).map L).sum
  set LP := ((Bp.map fun b => b ^ e).map L).sum
  set LM := ((Bm.map fun b => b ^ e).map L).sum
  have hrel : -LA - 2 * (LM - LP) = 0 := by
    have h := (cA.neg.sub ((cM.sub cP).const_mul 2))
    refine tendsto_nhds_unique (h.congr fun n => ?_) hlim
    have hc : ((A.card : PadicAlgCl l) + 2 * Bm.card) = 2 * Bp.card := by exact_mod_cast hcard
    have hl0 : (l : PadicAlgCl l) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
    field_simp
    linear_combination hc
  have hPn : ‖Bp.prod‖ = 1 := padicAlgCl_norm_multiset_prod_eq_one l Bp fun b hb => hn b (by simp [hb])
  have hMn : ‖Bm.prod‖ = 1 := padicAlgCl_norm_multiset_prod_eq_one l Bm fun b hb => hn b (by simp [hb])
  have hepn : ‖ep‖ = 1 := by
    rcases hpm with h | h <;> [skip; skip] <;>
      · have := congrArg norm h
        simpa [norm_mul, norm_neg, hPn, hMn] using this.symm
  have hep0 : ep ≠ 0 := norm_ne_zero_iff.1 (by rw [hepn]; exact one_ne_zero)
  set ρ := A.prod / ep ^ 2 with hρ
  have hρ1 : ‖ρ - 1‖ ≤ ‖(l : PadicAlgCl l)‖ ^ 2 := by
    have : ρ - 1 = (A.prod - ep ^ 2) / ep ^ 2 := by rw [hρ]; field_simp
    rw [this, norm_div, norm_pow, hepn, one_pow, div_one]
    exact hcong
  have hρ1' : ‖ρ - 1‖ < 1 := hρ1.trans_lt (pow_lt_one₀ (norm_nonneg _) hl1 two_ne_zero)
  obtain ⟨aR, bR, -⟩ := tendsto_padicLogApproxSeq_prod_and_powerSum hA l L (Multiset.replicate e ρ)
    (fun b hb => by rw [Multiset.eq_of_mem_replicate hb]; exact hρ1')
    (fun b hb => by rw [Multiset.eq_of_mem_replicate hb]; exact hLt ρ hρ1')
  rw [Multiset.prod_replicate] at aR bR
  rw [Multiset.map_replicate, Multiset.sum_replicate] at bR
  have hsq : Bp.prod ^ 2 = (ep * Bm.prod) ^ 2 := by
    rcases hpm with h | h <;> rw [h]; ring
  have hT : (A.map fun b => b ^ e).prod * ((Bm.map fun b => b ^ e).prod *
      (Bm.map fun b => b ^ e).prod) =
      ρ ^ e * ((Bp.map fun b => b ^ e).prod * (Bp.map fun b => b ^ e).prod) := by
    simp only [Multiset.prod_map_pow, Multiset.map_id']
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← pow_two Bp.prod, hsq, hρ]
    congr 1
    field_simp
  have hU := hA l _ _ _ _ aP aP bP bP
  have hTl := hA l _ _ _ _ aA (padicAlgCl_norm_mul_sub_one_lt l aM aM) bA (hA l _ _ _ _ aM aM bM bM)
  have hRU := hA l _ _ _ _ aR (padicAlgCl_norm_mul_sub_one_lt l aP aP) bR hU
  have heq : LA + (LM + LM) = e • L ρ + (LP + LP) := by
    refine tendsto_nhds_unique hTl ?_
    refine hRU.congr fun n => ?_
    exact congrArg (fun z => (z ^ (l ^ n) - 1) / (l : PadicAlgCl l) ^ n) hT.symm
  have hLρ : L ρ = 0 := by
    have h2 : (e : PadicAlgCl l) * L ρ = 0 := by
      rw [← nsmul_eq_mul]
      linear_combination -heq - hrel
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by exact_mod_cast (show e ≠ 0 by omega))
    · exact h
  have := hI l ρ hρ1 (by rw [← hLρ]; exact hLt ρ hρ1')
  rw [hρ] at this
  field_simp at this
  exact this

end FunctionFieldLFunctionRoots
end G
end PadicSections
