import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {c : Sys k → ℝ → ℝ}

theorem le_big (f : ℕ → ℝ) {M N : ℕ} (h : M ≤ N) : f M ≤ 1 + ∑ i ∈ Finset.range (N + 1), |f i| := by
  have := Finset.single_le_sum (f := fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  linarith [le_abs_self (f M)]
theorem one_big (f : ℕ → ℝ) (N : ℕ) : 1 ≤ 1 + ∑ i ∈ Finset.range (N + 1), |f i| := le_add_of_nonneg_right (by positivity)
theorem len_le {r N : ℕ} {n : Fin r → ℕ} (h : ∀ i, 0 < n i) (l : ∑ i, n i ≤ N) : r ≤ N ∧ ∀ i, n i ≤ N :=
  ⟨by simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) fun i _ => h i).trans l,
    fun i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans l⟩

theorem s_cond : St_cond := by
  intro k _ _ S c G N j₀ A b B θ hθ
  obtain ⟨i, hi⟩ := exists_nat_ge (b / (θ - 1))
  obtain ⟨j, ev, j2, j0, jb⟩ : ∃ j : ℕ, Even j ∧ 2 ≤ j ∧ j₀ ≤ j ∧ j + b ≤ θ * j := ⟨2 * (i + j₀ + 1), even_two_mul _, by omega, by omega, by
    rw [div_le_iff₀ (by linarith)] at hi
    have : (i : ℝ) ≤ (2 * (i + j₀ + 1) : ℕ) := by exact_mod_cast (by omega)
    nlinarith⟩
  choose! f hf using fun M hM => G.lowS M hM j j2 ev (1 / (N + 1)) (by positivity)
  obtain ⟨K, K1, hK⟩ : ∃ K, 1 ≤ K ∧ ∀ M ≤ N, f M ≤ K := ⟨_, one_big f N, fun M => le_big f⟩
  refine ⟨K ^ N * (|B j| + 1) * A ^ θ, fun γ r d n Λ W F n2 nN hΛ hW bd y => ?_⟩
  obtain ⟨rN, nN⟩ := len_le (fun i => by linarith [n2 i]) nN
  choose L hL bad using fun i => hf _ (n2 i) _ (F.1 i)
  obtain rfl := hΛ.uniq (IsEntirePartialLFunction₃.prod Finset.univ hL F.2)
  obtain ⟨t, ht, good⟩ : ∃ t ∈ Set.Icc y (y + 1), ∀ i, c (d i) y ^ j ≤ f (n i) * ‖L i (1 / 2 - j + t * I)‖ := by
    by_contra! h
    have := (measure_mono (μ := volume) (s := Set.Icc y (y + 1)) fun t ht => Set.mem_iUnion.2 ((h t ht).imp fun i hi => by exact ⟨ht, hi⟩)).trans
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => bad i y))
    rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at this
    rw [le_div_iff₀ (by positivity)] at this
    have : (r : ℝ) ≤ N := by exact_mod_cast rN
    linarith
  have w := (hW y).2 t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have w1 := (hW t).1
  have w2 := (hW y).1
  have A0 : 0 < A := by nlinarith
  have Q : 1 ≤ K ^ N * (|B j| + 1) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ K1) (by simp)
  refine le_of_pow_le_pow_left₀ (n := j) (by omega) (by positivity) ?_
  calc _ = ∏ i, c (d i) y ^ j := (Finset.prod_pow ..).symm
    _ ≤ ∏ i, K * ‖L i (1 / 2 - j + t * I)‖ := Finset.prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (G.one _ _)) _) fun i _ =>
        (good i).trans (mul_le_mul_of_nonneg_right (hK _ (nN i)) (norm_nonneg _))
    _ = K ^ r * ‖∏ i, L i (1 / 2 - j + t * I)‖ := by simp [Finset.prod_mul_distrib]
    _ ≤ K ^ N * ((|B j| + 1) * (A * W y) ^ (θ * j)) := by
        refine mul_le_mul (pow_le_pow_right₀ K1 rN) ((bd j j0 ev t).trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul (by linarith [le_abs_self (B j)]) ((Real.rpow_le_rpow_of_exponent_le w1 jb).trans
          (Real.rpow_le_rpow (by linarith) w (by positivity))) (by positivity) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc _ (A ^ θ), ← Real.mul_rpow A0.le (by linarith), mul_pow, ← mul_assoc, Real.rpow_mul_natCast (by positivity)]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ Q (by omega)) (by positivity)

theorem AnalyticConductorGrowth.left (G : AnalyticConductorGrowth S c) {e M : ℕ} {π : Sys k} (h : Big S 0 e π) (l : e < M) : ∃ b ≥ (0 : ℝ), ∀ R : ℝ, ∃ K ≥ (0 : ℝ), ∀ τ, IsCuspidalSystemOfRank S M τ →
    ∃ Λ, IsEntirePartialLFunction₃ S (tn π τ) Λ ∧ ∀ x y : ℝ, |x| ≤ R → ‖Λ (x + y * I)‖ ≤ K * c τ y ^ (e * |x| + b) := by
  obtain ⟨r, d, n, F, n0, ne⟩ := h
  choose b C hC using fun i => G.pair M (n i) (d i) (((len_le n0 ne).2 i).trans_lt l) (F.1 i)
  refine ⟨|∑ i, b i|, abs_nonneg _, fun R => ⟨|∏ i, C i R|, abs_nonneg _, fun τ hτ => ?_⟩⟩
  choose L hL bd using fun i => hC i R τ hτ
  refine ⟨_, IsEntirePartialLFunction₃.prod Finset.univ hL fun v hv => by rw [tn, F.2 v hv, finsetSum_tensorMultiset], fun x y hx => ?_⟩
  have c1 := G.one τ y
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => bd i x y hx).trans ?_
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by linarith), Finset.sum_add_distrib, ← Finset.sum_mul]
  refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le c1 (add_le_add ?_ (le_abs_self _))) (by positivity) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ne) (abs_nonneg _)

theorem AnalyticConductorGrowth.right (G : AnalyticConductorGrowth S c) {n : ℕ} {π : Sys k} (h : IsCuspidalSystemOfRank S n π) (M : ℕ) : ∃ b ≥ (0 : ℝ), ∀ R : ℝ, ∃ K ≥ (0 : ℝ), ∀ Y r (d : Fin r → Sys k) m, Fam S Y d m →
    (∀ i, n < m i) → ∑ i, m i ≤ M → ∃ Λ, IsEntirePartialLFunction₃ S (tn π Y) Λ ∧ ∀ x y : ℝ, |x| ≤ R → ‖Λ (x + y * I)‖ ≤ K * (∏ i, c (d i) y) ^ (n * |x| + b) := by
  choose! b C hC using fun M hM => G.pair M n π hM h
  refine ⟨_, zero_le_one.trans (one_big b M), fun R => ?_⟩
  obtain ⟨K, K1, hK⟩ : ∃ K, 1 ≤ K ∧ ∀ i ≤ M, C i R ≤ K := ⟨_, one_big (C · R) M, fun _ => le_big (C · R)⟩
  refine ⟨K ^ M, by positivity, fun Y r d m F nm mM => ?_⟩
  obtain ⟨rM, mM⟩ := len_le (fun i => (Nat.zero_le _).trans_lt (nm i)) mM
  choose L hL bd using fun i => hC _ (nm i) R _ (F.1 i)
  refine ⟨_, IsEntirePartialLFunction₃.prod Finset.univ hL fun v hv => by simp only [tn, F.2 v hv, tensor_comm₃ (π v), finsetSum_tensorMultiset], fun x y hx => ?_⟩
  have c0 := fun i => zero_le_one.trans (G.one (d i) y)
  rw [norm_prod, ← Real.finsetProd_rpow _ _ fun i _ => c0 i]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (bd i x y hx).trans (mul_le_mul (hK _ (mM i))
    (Real.rpow_le_rpow_of_exponent_le (G.one _ _) (add_le_add le_rfl (le_big b (mM i)))) (Real.rpow_nonneg (c0 i) _) (by linarith))).trans ?_
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ K1 rM) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (c0 i) _)

end GeneralLinearForms.NoTransfers
