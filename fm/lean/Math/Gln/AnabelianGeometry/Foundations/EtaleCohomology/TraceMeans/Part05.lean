import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.UnramifiedFunctions
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TraceMeansPart05
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements PadicSections.G.FunctionFieldLanglands
theorem co {κ : Type} (P : Finset κ) (w : κ → ℂ) (X : κ → Multiset ℂ) (h1 : ∀ k ∈ P, ∀ x ∈ X k, ‖x‖ = 1)
    (ht : Tendsto (fun n : ℕ => ∑ k ∈ P, w k * ((X k).map (· ^ n)).sum) atTop (𝓝 0)) : ∑ k ∈ P, w k * (X k).count 1 = 0 := by
  refine TraceMeansPart01.aux (insert 1 (P.biUnion fun k => (X k).toFinset)) (fun x => ∑ k ∈ P, w k * (X k).count x) (fun x hx => ?_) (ht.congr fun n => ?_) 1 (Finset.mem_insert_self _ _)
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.1 hx
      exact h1 k hk x (Multiset.mem_toFinset.1 hx)
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset (fun x hx => Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨k, hk, hx⟩)) fun x _ hx => ?_
    rw [Multiset.count_eq_zero.2 fun e => hx (Multiset.mem_toFinset.2 e)]; simp
theorem ex {ι Z : Type} (J : Finset ι) (S : Finset Z) (c γ : ι → ℂ) (t : ι → Z → ℂ) (r : ℝ) (q n d : ℕ) (hr : 0 < r) (hγ : ∀ i ∈ J, ‖γ i‖ = r) :
    (((∑ z ∈ S, ‖∑ i ∈ J, c i * γ i ^ n * t i z‖ ^ 2) / (r ^ 2 * (q : ℝ) ^ d) ^ n : ℝ) : ℂ) =
      ∑ k ∈ J ×ˢ J, c k.1 * star (c k.2) * ((γ k.1 / γ k.2) ^ n * (∑ z ∈ S, t k.1 z * star (t k.2 z)) / ((q : ℂ) ^ n) ^ d) := by
  push_cast
  simp only [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_product_right, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e := hγ _ (Finset.mem_product.1 hk).2
  have g0 : γ k.2 ≠ 0 := by rw [← norm_pos_iff, e]; exact hr
  have g1 : (starRingEnd ℂ) (γ k.2) ≠ 0 := by simpa using g0
  rw [← e, ← Complex.mul_conj']
  simp only [Finset.sum_div, Finset.mul_sum, map_mul, map_pow, mul_pow, div_pow, Complex.star_def]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm d n, ← div_div]
  field_simp
theorem main : Pts → PairMeanDetectsIsomorphism → UnitPowerSumVanishing → SingleModulusStatement := by
  intro hp hH _ ka kb _ _ _ l _ A _ _ _ a d io hb h hd ι J R c γ r hr
  induction J using Finset.strongInduction generalizing c with
  | H J ih =>
  intro hJ ht
  by_cases e : ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, γ i ^ n * (R i).tr n z = γ j ^ n * (R j).tr n z
  · obtain ⟨i, hi, j, hj, ij, e⟩ := e
    have k : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ∑ m ∈ J, c m * γ m ^ n * (R m).tr n z =
        ∑ m ∈ J.erase j, (c m + if m = i then c j else 0) * γ m ^ n * (R m).tr n z := fun n hn z hz => by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', if_pos (Finset.mem_erase.2 ⟨ij, hi⟩)]
      rw [mul_assoc (c j), e n hn z hz, ← mul_assoc]
      exact (Finset.sum_erase_add J _ hj).symm
    intro n hn z hz
    rw [k n hn z hz]
    refine ih _ (Finset.erase_ssubset hj) _ (fun m hm => hJ m (Finset.mem_of_mem_erase hm)) (ht.congr' ?_) n hn z hz
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1
    exact finsum_mem_congr rfl fun z hz => by rw [k n hn z hz]
  have g0 : ∀ j ∈ J, γ j ≠ 0 := fun j hj e => by have := (hJ j hj).2; rw [e] at this; simp at this; exact hr.ne this
  have hX := fun (k : ι × ι) (hk : k ∈ J ×ˢ J) => hH ka kb l A a d io hb h hd (R k.1) (R k.2) (γ k.1 / γ k.2) (hJ _ (Finset.mem_product.1 hk).1).1 (hJ _ (Finset.mem_product.1 hk).2).1
    (by rw [map_div₀, norm_div, (hJ _ (Finset.mem_product.1 hk).1).2, (hJ _ (Finset.mem_product.1 hk).2).2, div_self hr.ne'])
  choose! X x1 x2 x3 x4 using hX
  have t1 := tendsto_finsetSum (J ×ˢ J) fun k hk => (x2 k hk).const_mul (io (c k.1) * star (io (c k.2)))
  have t2 := ((Complex.continuous_ofReal.tendsto 0).comp ht).sub t1
  simp only [mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, sub_zero] at t2
  have z1 := co (J ×ˢ J) (fun k => io (c k.1) * star (io (c k.2))) X x1 (t2.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf := ContinuousUnramifiedFunctions.finite_PQ hp hb h hd hn
    simp only [comp, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, map_mul, map_pow, map_div₀]
    rw [ex J _ (fun i => io (c i)) (fun i => io (γ i)) (fun i z => io ((R i).tr n z)) r _ n d hr fun i hi => (hJ i hi).2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring))
  have z2 : ∑ i ∈ J, ‖io (c i)‖ ^ 2 * ((X (i, i)).count 1 : ℝ) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← z1, Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j hj ij => ?_, ← Complex.mul_conj']; · rfl
    rw [Multiset.count_eq_zero.2 fun h1 => e ⟨i, hi, j, hj, ij.symm, fun n hn z hz => ?_⟩]; · simp
    have := g0 j hj
    rw [← x3 (i, j) (Finset.mem_product.2 ⟨hi, hj⟩) h1 n hn z hz, div_pow]
    field_simp
  intro n _ z _
  refine Finset.sum_eq_zero fun i hi => ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 z2 i hi
  have m := x4 (i, i) (Finset.mem_product.2 ⟨hi, hi⟩) rfl (div_self (g0 i hi))
  have : c i = 0 := by simpa [m] using this
  simp [this]
end PadicSections.G.TraceMeansPart05
