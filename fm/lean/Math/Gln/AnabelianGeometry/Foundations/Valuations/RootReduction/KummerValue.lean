import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.RootReduction.FixedRoots

noncomputable section

namespace PadicSections
namespace G
namespace KummerValueAtFixedRoot

open Polynomial RootReductionIntegrality ValuationTaylorExpansion

variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime] [CharP E p] (W : ValuationSubring E)

theorem kummer (x : E ≃+* E) (N : ℕ) (hN : 1 ≤ N)
    (hxv : ∀ a ∈ W, W.valuation (x a - a ^ (p ^ N)) < 1)
    (BF BG : E[X]) (hBc : ∀ k, BF.coeff k ∈ W) (hBk : ∀ k, IsFrobeniusPowerFixed p (BG.coeff k))
    (hBB : ∀ k, W.valuation (BG.coeff k - BF.coeff k) < 1) {α r : E} (hαW : α ∈ W)
    (hrk : IsFrobeniusPowerFixed p r) (har : W.valuation (α - r) < 1) (hB0 : BG.eval r ≠ 0)
    (q : ℕ) (hq1 : 1 ≤ q) (hqd : q ∣ p ^ N - 1) (w : E) (hw : w ^ q = BF.eval α)
    (hζ : (x w / w) ^ q = 1) : x w / w = (BG.eval r) ^ ((p ^ N - 1) / q) := by
  have hrW := k_mem W hrk
  have hbW : BF.eval α ∈ W := eval_mem W BF hBc hαW
  have hb0k : IsFrobeniusPowerFixed p (BG.eval r) := k_eval BG hBk hrk
  have hb0W := k_mem W hb0k
  have hv0 : W.valuation (BG.eval r) = 1 := k_val W hb0k hB0
  have hbb : W.valuation (BF.eval α - BG.eval r) < 1 :=
    cl_eval W BF BG hBc (fun k => cl_symm W (hBB k)) hαW hrW har
  have hvb : W.valuation (BF.eval α) = 1 := by
    refine le_antisymm (val_le W _ hbW) (not_lt.1 fun h => ?_)
    have e : BG.eval r = (BG.eval r - BF.eval α) + BF.eval α := by ring
    have : W.valuation (BG.eval r) < 1 := by
      rw [e]; exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt (cl_symm W hbb) h)
    rw [hv0] at this; exact lt_irrefl _ this
  have hq0 : q ≠ 0 := by omega
  have hwW : w ∈ W := by
    apply mem_of_integral W
    refine ⟨Polynomial.X ^ q - Polynomial.C (⟨BF.eval α, hbW⟩ : W),
      Polynomial.monic_X_pow_sub_C _ hq0, ?_⟩
    simp [hw]
  have hvw : W.valuation w = 1 := by
    refine le_antisymm (val_le W _ hwW) (not_lt.1 fun h => ?_)
    have h1 := pow_lt_one₀ zero_le' h hq0
    rw [← map_pow, hw, hvb] at h1; exact lt_irrefl _ h1
  have hw0 : w ≠ 0 := by
    intro h; rw [h, map_zero] at hvw; exact zero_ne_one hvw
  have hpN : 1 ≤ p ^ N := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have ew : w ^ (p ^ N) = w ^ (p ^ N - 1) * w := by
    rw [← pow_succ, Nat.sub_add_cancel hpN]
  have h1 : W.valuation (x w / w - w ^ (p ^ N - 1)) < 1 := by
    have e : x w / w - w ^ (p ^ N - 1) = (x w - w ^ (p ^ N)) * w⁻¹ := by
      rw [ew]; field_simp
    rw [e, map_mul, map_inv₀, hvw, inv_one, mul_one]
    exact hxv w hwW
  obtain ⟨M, hM⟩ := hqd
  have hMd : (p ^ N - 1) / q = M := by rw [hM]; exact Nat.mul_div_cancel_left M (by omega)
  have ewb : w ^ (p ^ N - 1) = (BF.eval α) ^ M := by rw [hM, pow_mul, hw]
  have h2 := cl_pow W hbW hb0W hbb M
  have hζk : IsFrobeniusPowerFixed p (x w / w) := by
    refine ⟨N, hN, ?_⟩
    have e1 : (x w / w) ^ (p ^ N - 1) = 1 := by rw [hM, pow_mul, hζ, one_pow]
    rw [show p ^ N = (p ^ N - 1) + 1 from (Nat.sub_add_cancel hpN).symm, pow_succ, e1, one_mul]
  rw [hMd]
  apply k_eq W hζk (k_pow hb0k M)
  rw [ewb] at h1
  exact cl_trans W h1 h2

end KummerValueAtFixedRoot
end G
end PadicSections

end
