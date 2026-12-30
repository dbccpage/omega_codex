import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Convergence
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem geo {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (t : Finset ℕ) : ∑ j ∈ t, r ^ j ≤ Real.exp (2 * r) := by
  have hlt : r < 1 := by linarith
  refine ((summable_geometric_of_lt_one h0 hlt).sum_le_tsum t fun j _ => pow_nonneg h0 j).trans ?_
  rw [tsum_geometric_of_lt_one h0 hlt]
  refine le_trans ?_ (Real.add_one_le_exp (2 * r))
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

theorem pure {P : Type} (r : P → ℝ) (h0 : ∀ v, 0 ≤ r v) (h1 : ∀ v, r v ≤ 1 / 2) (hs : Summable r) :
    Summable fun n : P →₀ ℕ => n.prod fun v j => r v ^ j := by
  have hF : ∀ n : P →₀ ℕ, 0 ≤ n.prod fun v j => r v ^ j := fun n => Finset.prod_nonneg fun v _ => pow_nonneg (h0 v) _
  refine summable_of_sum_le (c := Real.exp (2 * ∑' v, r v)) hF fun u => ?_
  set T := u.biUnion Finsupp.support
  set t : P → Finset ℕ := fun v => u.image (· v)
  have hu : u ⊆ T.finsupp t := fun n hn => Finset.mem_finsupp_iff.2
    ⟨Finset.subset_biUnion_of_mem Finsupp.support hn, fun v _ => Finset.mem_image_of_mem _ hn⟩
  calc ∑ n ∈ u, (n.prod fun v j => r v ^ j) ≤ ∑ n ∈ T.finsupp t, n.prod fun v j => r v ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hu fun n _ _ => hF n
    _ = ∏ v ∈ T, ∑ j ∈ t v, r v ^ j := by
        rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Function.Embedding.coeFn_mk, Finsupp.prod_of_support_subset _ (Finsupp.support_indicator_subset _ _) _ (fun _ _ => pow_zero _),
          ← Finset.prod_attach]
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [Finsupp.indicator_of_mem x.2]
    _ ≤ ∏ v ∈ T, Real.exp (2 * r v) :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun j _ => pow_nonneg (h0 v) _) fun v _ => geo (h0 v) (h1 v) _
    _ = Real.exp (2 * ∑ v ∈ T, r v) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hs.sum_le_tsum T fun v _ => h0 v) (by norm_num))

theorem zero {P : Type} (l : P → ℝ) (σ : ℝ) (h1 : ∀ v, Real.exp (-σ * l v) ≤ 1 / 2) (hs : Summable fun v => Real.exp (-σ * l v)) :
    Summable fun n : P →₀ ℤ => if ∀ v, 0 ≤ n v then Real.exp (-σ * n.sum fun v j => (j : ℝ) * l v) else 0 := by
  have hi : Function.Injective (Finsupp.mapRange (Nat.cast : ℕ → ℤ) rfl : (P →₀ ℕ) → (P →₀ ℤ)) :=
    Finsupp.mapRange_injective _ rfl Nat.cast_injective
  rw [← hi.summable_iff]
  · refine (pure _ (fun v => (Real.exp_pos _).le) h1 hs).congr fun n => ?_
    rw [Function.comp_apply, if_pos (fun v => by simp), Finsupp.sum_mapRange_index (fun v => by simp), Finsupp.sum, Finset.mul_sum,
      Real.exp_sum, Finsupp.prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · intro n hn
    rw [if_neg]
    intro h
    refine hn ⟨Finsupp.mapRange Int.toNat rfl n, ?_⟩
    ext v
    simp [h v]

theorem shift {P : Type} (l : P → ℝ) (σ : ℝ) (m : P →₀ ℤ)
    (h : Summable fun n : P →₀ ℤ => if ∀ v, 0 ≤ n v then Real.exp (-σ * n.sum fun v j => (j : ℝ) * l v) else 0) :
    Summable fun n : P →₀ ℤ => if ∀ v, m v ≤ n v then Real.exp (-σ * n.sum fun v j => (j : ℝ) * l v) else 0 := by
  rw [← (Equiv.addRight m).summable_iff]
  refine (h.mul_right (Real.exp (-σ * m.sum fun v j => (j : ℝ) * l v))).congr fun n => ?_
  rw [Function.comp_apply, Equiv.coe_addRight, Finsupp.sum_add_index' (fun v => by simp) (fun v a b => by push_cast; ring)]
  simp only [Finsupp.add_apply, le_add_iff_nonneg_left]
  split_ifs
  · rw [← Real.exp_add]; congr 1; ring
  · rw [zero_mul]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → FinitePlacesEulerSumConverges := by
  intro h1 h2 k _ _ σ hσ m
  have hq : ∀ v : Pl k, 2 ≤ q v := (h1 k).1
  have e : ∀ v : Pl k, Real.exp (-σ * Real.log (q v)) = q v ^ (-σ) := fun v => by
    rw [Real.rpow_def_of_pos (by linarith [hq v])]; congr 1; ring
  refine shift _ σ m (zero _ σ (fun v => ?_) ?_)
  · rw [e, Real.rpow_neg (by linarith [hq v]), one_div]
    refine inv_anti₀ (by norm_num) ((hq v).trans ?_)
    conv_lhs => rw [← Real.rpow_one (q v)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hq v]) hσ.le
  · simp only [e]; exact h2 k σ hσ

end GeneralLinearForms.Proofs₂.IdeleIntegralFinitePlaces
