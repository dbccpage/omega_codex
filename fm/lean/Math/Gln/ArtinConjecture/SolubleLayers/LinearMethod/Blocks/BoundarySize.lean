import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.StrictBoundaryNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.StrictBoundaryNorm
open ArtinSoluble.L.Pow
variable {p : ℕ} [hp : Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
theorem scale_algebraMap (R : Type) [NormedCommRing R] [NormedAlgebra C R] [NormOneClass R] {t : C} (h0 : 0 < ‖t‖) (h1 : ‖t‖ < 1) :
    IsScale (algebraMap C R t) := ⟨(norm_pos_iff.1 h0).isUnit.map _, by simpa, fun x => by simp [← Algebra.smul_def, norm_smul]⟩
variable [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] (E : Edge p G) {d : G}
theorem norm_root {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) : ‖ζ - 1‖ ^ (p ^ n * (p - 1)) = (p : ℝ)⁻¹ := by
  have le {a b : C} (h : IsPrimitiveRoot a (p ^ (n + 1))) (k : IsPrimitiveRoot b (p ^ (n + 1))) : ‖b - 1‖ ≤ ‖a - 1‖ := by
    obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one k.pow_eq_one
    exact pow_sub_one_le (sub_le (h.isOfFinOrder (NeZero.ne _)).norm_eq_one.le norm_one.le rfl) le_rfl i
  rw [← norm_p p C, ← Polynomial.eval_one_cyclotomic_prime_pow (p := p) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp.1, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun b hb => ?_
  have k := isPrimitiveRoot_of_mem_primitiveRoots hb
  simpa [norm_sub_rev 1 b] using (le k h).antisymm (le h k)

theorem centre_θ (z : Roots p C) (h : E.ℓ d ≠ 1) : ∀ᶠ n : ℕ in atTop, centre p ‖(E.ℓ d).toAdd‖ ‖(E.θ z n d : C) - 1‖ = -n := by
  have p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  obtain ⟨v, hv⟩ : ∃ v : ℤ, ‖(E.ℓ d).toAdd‖ = (p : ℝ) ^ v := ⟨_, Padic.norm_eq_zpow_neg_valuation h⟩
  filter_upwards [eventually_gt_atTop v.natAbs] with n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, v = (k + 1 : ℕ) - n := ⟨(v + n - 1).toNat, by omega⟩
  rw [zpow_natCast_sub_natCast₀ (by positivity)] at hv
  have := congrArg (Real.logb p) (norm_root (n := k) (ζ := (E.θ z n d : C))
    (z.isPrimitiveRoot (by rw [norm_div, hv, norm_pow, Padic.norm_p, inv_pow]; field_simp)))
  rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one p1, Nat.cast_mul, Nat.cast_pred hp.out.pos, Nat.cast_pow] at this
  rw [centre, hv, show -(n : ℝ) = Real.logb p ((p : ℝ) ^ n)⁻¹ by simp [Real.logb_pow, Real.logb_self_eq_one p1]]
  congr 1; field_simp; linear_combination -p * this

variable (C) in
theorem eventually_lt (hd : d ∈ E.D) (h : E.ℓ d ≠ 1) {r : ℝ} (hr : r < 1) (c : ℕ) :
    ∀ᶠ χ : Chars G C in E.near C, r < ‖(χ d : C) - 1‖ ^ c := by
  obtain ⟨m, hm⟩ := E.exists_pow_le C hd h
  obtain ⟨s, a, b⟩ := exists_between hr
  filter_upwards [hm, E.eventually_le_pow C b (m * c)] with χ h k
  exact a.trans_le (k.trans (by rw [pow_mul]; gcongr))
end ArtinSoluble.L.Blk.StrictBoundaryNorm
