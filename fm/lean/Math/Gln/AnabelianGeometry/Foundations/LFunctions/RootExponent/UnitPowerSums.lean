import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootExponent.PrincipalUnits
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UnitPower

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem tendsto_multiset_map_sum_padicAlgCl {ι : Type} (W : Multiset ι) (f : ι → ℕ → PadicAlgCl l)
    (g : ι → PadicAlgCl l) (h : ∀ w ∈ W, Tendsto (f w) atTop (𝓝 (g w))) :
    Tendsto (fun j => (W.map fun w => f w j).sum) atTop (𝓝 (W.map g).sum) := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a W)).add
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))

theorem tendsto_pow_mul_prime_pow_one (u : PadicAlgCl l) (e : ℕ) (hu : ‖u ^ e - 1‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => u ^ (e * m * l ^ N)) atTop (𝓝 1) := by
  have hn : ‖u ^ e‖ = 1 := padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hu
  have hz : ‖u ^ (e * m) - 1‖ < 1 := by
    rw [pow_mul]; exact lt_of_le_of_lt (ultrametric_norm_pow_sub_one_le _ hn.le m) hu
  have := tendsto_norm_pow_prime_pow_sub_one l _ hz
  refine tendsto_iff_norm_sub_tendsto_zero.2 (this.congr fun N => ?_)
  rw [← pow_mul]

theorem tendsto_powerSum_mul_prime_pow_card (U : Multiset (PadicAlgCl l)) (e : ℕ) (hU : ∀ u ∈ U, ‖u ^ e - 1‖ < 1)
    (m : ℕ) : Tendsto (fun N : ℕ => ps U (e * m * l ^ N)) atTop (𝓝 (U.card : PadicAlgCl l)) := by
  have := tendsto_multiset_map_sum_padicAlgCl U (fun u N => u ^ (e * m * l ^ N)) (fun _ => 1)
    (fun u hu => tendsto_pow_mul_prime_pow_one u e (hU u hu) m)
  simpa [ps] using this

theorem finset_sum_multiset_map_sum_comm (W : Multiset (PadicAlgCl l)) (s : Finset ℕ)
    (f : PadicAlgCl l → ℕ → PadicAlgCl l) :
    ∑ i ∈ s, (W.map fun w => f w i).sum = (W.map fun w => ∑ i ∈ s, f w i).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih => simp [Finset.sum_add_distrib, ih]

theorem pow_eq_pow_mod_of_pow_eq_one₄ (x : PadicAlgCl l) (R : ℕ) (hx : x ^ R = 1) (a : ℕ) :
    x ^ a = x ^ (a % R) := by
  conv_lhs => rw [← Nat.div_add_mod a R]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

theorem sum_range_pow_succ_eq_zero_of_pow_eq_one (t : PadicAlgCl l) (R : ℕ) (ht : t ^ R = 1) (h1 : t ≠ 1) :
    ∑ i ∈ Finset.range R, t ^ (i + 1) = 0 := by
  have hg := geom_sum_mul t R
  rw [ht, sub_self] at hg
  have h0 : ∑ i ∈ Finset.range R, t ^ i = 0 :=
    (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 h1)
  simp only [pow_succ, ← Finset.sum_mul, h0, zero_mul]

end FunctionFieldLFunctionRoots
end G
end PadicSections
