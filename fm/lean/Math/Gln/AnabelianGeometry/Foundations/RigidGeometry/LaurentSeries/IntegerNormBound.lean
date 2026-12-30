import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
noncomputable section
open Filter Topology Classical
namespace PadicSections.G.LtL_L1_A
open PadicSections.G.LocalCurveModels

variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem norm_laurentCoeff_le (x : K) (j : Fin (r + 1)) (i : ℤ) : ‖L.co x j i‖ ≤ ‖x‖ :=
  (L.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i

theorem laurentCoeff_sub_laurentCoeff (x y : K) (j : Fin (r + 1)) (i : ℤ) : L.co x j i - L.co y j i = L.co (x - y) j i := by
  simp [map_sub]

theorem laurentCoeff_add₃ (x y : K) (j : Fin (r + 1)) (i : ℤ) : L.co (x + y) j i = L.co x j i + L.co y j i := by
  simp [map_add]

theorem laurentCoeff_injective {x y : K} (h : L.co x = L.co y) : x = y := by
  have : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 fun j i => by simp [map_sub, h]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem laurentCoeff_of {f : LaurentCoefficientFamily r S} (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M)
    (ht : ∀ j, Tendsto (f j) atBot (𝓝 0)) : L.co (L.of f) = f :=
  epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)

theorem of_eq_of_laurentCoeff_eq {x : K} {f : LaurentCoefficientFamily r S} (h : L.co x = f) : L.of f = x := by
  have hr := (L.rg f).1 ⟨x, h⟩
  exact laurentCoeff_injective L ((laurentCoeff_of L hr.1 hr.2).trans h.symm)

theorem laurentCoeff_mul_eq_tsum (x y : K) (j : Fin (r + 1)) (n : ℤ) :
    L.co (x * y) j n = ∑' i, L.co x j i * L.co y j (n - i) := (L.mu x y j n).tsum_eq.symm

theorem laurentCoeff_one (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]

theorem tendsto_laurentCoeff_atBot (x : K) (j : Fin (r + 1)) : Tendsto (L.co x j) atBot (𝓝 0) :=
  ((L.rg (L.co x)).1 ⟨x, rfl⟩).2 j

include L in
theorem laurentRing_isUltrametricDist : IsUltrametricDist K := by
  have := L.ul.1
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  refine (L.nr _ _ (le_max_of_le_left (norm_nonneg _))).2 fun j i => ?_
  rw [laurentCoeff_add₃]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_laurentCoeff_le L x j i) (norm_laurentCoeff_le L y j i))

include L in
theorem laurentRing_norm_one_le : ‖(1 : K)‖ ≤ 1 :=
  (L.nr 1 1 zero_le_one).2 fun j i => by
    rw [laurentCoeff_one]; split_ifs
    · exact L.ul.2.2
    · simp

include L in
theorem laurentRing_completeSpace : CompleteSpace K := by
  have := L.ul.1
  have := L.ul.2.1
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hlip : ∀ j i, LipschitzWith 1 (fun x : K => L.co x j i) := fun j i =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, laurentCoeff_sub_laurentCoeff]
      exact norm_laurentCoeff_le L _ j i
  have hc : ∀ j i, ∃ a, Tendsto (fun n => L.co (u n) j i) atTop (𝓝 a) := fun j i =>
    cauchySeq_tendsto_of_complete ((hlip j i).uniformContinuous.comp_cauchySeq hu)
  choose f hf using hc
  have hunif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ j i, ‖L.co (u n) j i - f j i‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn j i => ?_⟩
    have h1 : Tendsto (fun m => ‖L.co (u n) j i - L.co (u m) j i‖) atTop
        (𝓝 ‖L.co (u n) j i - f j i‖) := (tendsto_const_nhds.sub (hf j i)).norm
    refine le_of_tendsto h1 (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    rw [laurentCoeff_sub_laurentCoeff]
    exact (norm_laurentCoeff_le L _ j i).trans (by rw [← dist_eq_norm]; exact (hN n hn m hm).le)
  obtain ⟨N1, hN1⟩ := hunif 1 one_pos
  have hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M := ⟨‖u N1‖ + 1, fun j i => by
    have h := hN1 N1 le_rfl j i
    have h2 := norm_laurentCoeff_le L (u N1) j i
    calc ‖f j i‖ = ‖L.co (u N1) j i - (L.co (u N1) j i - f j i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖L.co (u N1) j i‖ + ‖L.co (u N1) j i - f j i‖ := norm_sub_le _ _
      _ ≤ ‖u N1‖ + 1 := add_le_add h2 h⟩
  have ht : ∀ j, Tendsto (f j) atBot (𝓝 0) := by
    intro j
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
    filter_upwards [(NormedAddGroup.tendsto_nhds_zero.1 (tendsto_laurentCoeff_atBot L (u N) j)) (ε / 2)
      (by positivity)] with i hi
    have h := hN N le_rfl j i
    calc ‖f j i‖ = ‖L.co (u N) j i - (L.co (u N) j i - f j i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖L.co (u N) j i‖ + ‖L.co (u N) j i - f j i‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hi h
      _ = ε := by ring
  refine ⟨L.of f, ?_⟩
  have hco := laurentCoeff_of L hb ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have : ‖u n - L.of f‖ ≤ ε / 2 := (L.nr _ _ (by positivity)).2 fun j i => by
    rw [← laurentCoeff_sub_laurentCoeff, hco]; exact hN n hn j i
  linarith

include L in
theorem laurentRing_complete_ultrametric : IsCompleteUltrametricRing K := ⟨laurentRing_isUltrametricDist L, laurentRing_completeSpace L, laurentRing_norm_one_le L⟩

theorem norm_natCast_le_one_of_norm_one_le [IsUltrametricDist S] (h1 : ‖(1 : S)‖ ≤ 1) (k : ℕ) : ‖(k : S)‖ ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih h1)

theorem norm_intCast_le_one_of_norm_one_le [IsUltrametricDist S] (h1 : ‖(1 : S)‖ ≤ 1) (k : ℤ) : ‖(k : S)‖ ≤ 1 := by
  cases k with
  | ofNat k => simpa using norm_natCast_le_one_of_norm_one_le h1 k
  | negSucc k =>
    rw [Int.cast_negSucc, norm_neg]
    exact_mod_cast norm_natCast_le_one_of_norm_one_le h1 (k + 1)

end PadicSections.G.LtL_L1_A
