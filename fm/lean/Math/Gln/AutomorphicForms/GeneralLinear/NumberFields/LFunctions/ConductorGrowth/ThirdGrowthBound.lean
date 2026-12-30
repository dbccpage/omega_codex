import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.FirstGrowthBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Criterion

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top A
open GeneralLinearForms.Arcs (HasRoots eulerTw)
open GeneralLinearForms.NoTransfers (finOrder euler_tw euler_prod finsetSum_tensorMultiset tensor_comm₃ le_big one_big)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (a : Pl k → ℕ) (l : (k →+* ℂ) → Multiset ℂ)

theorem A.one_le_cnd_real (y : ℝ) : 1 ≤ analyticConductor S a l y := one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun v _ => one_le_pow₀ (by linarith [(numberFieldPlaces_residueCard_holds k).1 v]))
  (by simpa using (mle (∑ σ, l σ) (f := fun _ => 1) (g := fun z => 1 + ‖z + y * I‖) (K := 1) fun z _ => ⟨zero_le_one, by simp⟩).2)

theorem A.slow {D : ℕ} (h : (∑ σ, l σ).card ≤ D) (y t : ℝ) : analyticConductor S a l y ≤ (1 + |y - t|) ^ D * analyticConductor S a l t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) h) (zero_le_one.trans (one_le_cnd_real S a l t)))
  rw [analyticConductor, analyticConductor, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (mle _ fun z _ => ⟨by positivity, ?_⟩).2 (Finset.prod_nonneg fun v _ => pow_nonneg (q_pos v).le _)
  have := norm_add_le (z + t * I) ((y - t : ℝ) * I)
  rw [norm_mul, norm_I, norm_real, Real.norm_eq_abs, show z + t * I + (y - t : ℝ) * I = z + y * I by push_cast; ring] at this
  nlinarith [mul_nonneg (abs_nonneg (y - t)) (norm_nonneg (z + t * I))]

theorem s_c (cd : St_cond k) (sh : St_shift k) (ha : StandardLFunctionGrowth k) (hb : RankinSelbergStripBound k) : RankinSelbergParameterBound k := by
  intro M _ S ne un π γ θ hπ h0 θ1
  have n1 := π.pos
  choose! b Cb hb' using fun m (hm : π.n < m) => (hb m (by omega) S ne un π _ hm hπ).2
  set D := Fintype.card (k →+* ℂ) * M
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, ∀ m ≤ M, b m ≤ b₀ := ⟨_, fun m h => Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 θ1)).eventually_ge_atTop (b₀ + 1 : ℝ)] with j j2 jθ
  obtain ⟨i, ev, i1, i2⟩ : ∃ i, Even i ∧ j + b₀ ≤ i ∧ i ≤ j + b₀ + 1 := ⟨2 * ((j + b₀ + 1) / 2), even_two_mul _, by omega, by omega⟩
  choose! Ca Ca0 ha' using fun m (hm : π.n < m) => (ha m (by omega) S ne un).2 i (by omega) ev (1 / (M + 1)) (by positivity)
  obtain ⟨K, K1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ m ≤ M, |Cb m j| * ((2 ^ D) ^ i * Ca m) ^ π.n ≤ K := ⟨_, one_big _ M, fun _ => le_big fun m => |Cb m j| * ((2 ^ D) ^ i * Ca m) ^ π.n⟩
  refine ⟨K ^ M, fun r f α β rM H => ?_⟩
  choose f1 f2 p hβ using H
  choose a l c using fun e => cd.ex (f e) S (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, p e v hv⟩)
  choose h L s _ using fun e => (sh _ (by have := f1 e; omega : (f e).n ≥ 2)).choose_spec.2 S ne un _ _ _ _ _ rfl (p e) (hβ e) (c e)
  choose Λ hΛ using fun e => (hb _ (by have := f1 e; omega) S ne un π _ (f1 e) hπ).1 _ _ rfl (p e)
  have h' := fun e v => And.intro (h e v).1 (h e v).2.1
  have bd := fun e R => hb' _ (f1 e) R _ _ _ _ _ rfl (p e) (c e) (hΛ e)
  have lc (e) : (∑ σ, l e σ).card ≤ D := (card_sum_eq_card_embeddings_mul cd (c e)).trans_le (Nat.mul_le_mul_left _ (f2 e))
  have c1 := fun e => one_le_cnd_real S (a e) (l e)
  have dL : Differentiable ℂ fun z => ∏ e, L e z := .fun_finsetProd fun e _ => (s e).1
  refine ⟨fun z => ∏ e, Λ e z, fun z => ∏ e, L e z, finOrder (.fun_finsetProd fun e _ => (hΛ e).1) fun R => ?_,
    ⟨fun z => (dL.analyticAt z).meromorphicAt, fun z _ => dL.analyticAt z, 2, fun z hz => ?_⟩, ⟨2, fun z hz => ?_⟩, fun z hz => ?_⟩
  · refine ⟨∏ e, |Cb (f e).n R| * analyticConductor S (a e) (l e) 0 ^ (π.n * R + b (f e).n), ∑ e, D * (π.n * R + b (f e).n), fun x y hx => ?_⟩
    rw [norm_prod, Real.rpow_sum_of_pos (by positivity), ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun e _ => (bd e R x y hx).trans ?_
    have := c1 e y
    have := c1 e 0
    have := (abs_nonneg x).trans hx
    rw [mul_assoc, Real.rpow_natCast_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le (c1 e y) (by gcongr)).trans (Real.rpow_le_rpow (by positivity) ?_ (by positivity))) (by positivity) (abs_nonneg _)
    simpa [mul_comm] using slow S _ _ (lc e) y 0
  · beta_reduce
    rw [tw_one]
    exact (euler_prod Finset.univ (fun e => (part_std (h' e) (s e)).2) (fun v _ => Finset.sum_apply v _ β) z hz).tprod_eq.symm
  · beta_reduce
    rw [Finset.prod_range]
    have u {δ : Sys k} {P P'} (g : IsEuler S (fun v => eulerFactorPolynomial (δ v)) P) (g' : IsEuler S (fun v => eulerFactorPolynomial (δ v)) P') : P z = P' z := (g z hz).unique (g' z hz)
    refine u (euler_prod Finset.univ (fun e => (hΛ e).2) fun _ _ => rfl) (euler_prod (L := fun u : Fin π.n => eulerTw (γ u) (∑ e, β e)) Finset.univ (fun u =>
      euler_tw (S := S) (m := ∑ e, (f e).n) (τ := fun v => ∑ e, α e v) (a := γ u) (fun v hv => ⟨?_, fun w hw => ?_⟩) (fun v hv => ?_) fun v => ?_) fun v _ => ?_)
    · rw [Multiset.card_sum]
      exact Finset.sum_le_sum fun e _ => (p e v hv).1.le
    · obtain ⟨e, -, he⟩ := Multiset.mem_sum.1 hw
      exact ((h e v).2.2 hv).2 w he
    · rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun e _ => ((h e v).2.2 hv).1
    · split_ifs with hv
      · rw [h0 u v hv, norm_zero]
      · exact Descent.unr k π v _ (hπ v hv) _ (Multiset.mem_map_of_mem _ (Multiset.mem_range.2 u.2))
    · rw [← finsetSum_tensorMultiset, tensor_comm₃, ← Finset.sum_range fun u => (∑ e, α e v).map (γ u v * ·), ten, Multiset.bind_map]; rfl
  have bad := fun e => (ha' _ (f1 e) _ _ _ _ _ _ _ rfl (p e) (hβ e) (c e) (s e) (cut (h' e) (part_std (h' e) (s e)) fun v hv => ((h e v).2.2 hv).1) z.im).2.2.2.2
  obtain ⟨t, ht, good⟩ : ∃ t ∈ Set.Icc z.im (z.im + 1), ∀ e, analyticConductor S (a e) (l e) t ^ i ≤ Ca (f e).n * ‖L e (1 / 2 - i + t * I)‖ := by
    by_contra! g
    have := (measure_mono (μ := volume) (s := Set.Icc z.im (z.im + 1)) fun t ht => Set.mem_iUnion.2 ((g t ht).imp fun e he => by exact ⟨ht, fun w => he.not_ge w.1⟩)).trans
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun e _ => bad e))
    rw [Real.volume_Icc, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at this
    rw [le_div_iff₀ (by positivity)] at this
    have : (r : ℝ) ≤ M := mod_cast rM
    linarith
  have i1' : (j + b₀ : ℝ) ≤ i := mod_cast i1
  have i2' : (i : ℝ) ≤ j + b₀ + 1 := mod_cast i2
  have j2' : (2 : ℝ) ≤ j := mod_cast j2
  have b0 : (0 : ℝ) ≤ b₀ := b₀.cast_nonneg
  have tz : |t - z.im| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have zj : |z.re| ≤ j := abs_le.2 ⟨by linarith, by linarith⟩
  have re : (1 / 2 - i + t * I : ℂ).re = 1 / 2 - i := by simp
  refine ⟨1 / 2 - i + t * I, ⟨by rw [re]; linarith, by rw [re]; linarith, by simpa using tz⟩, ?_⟩
  beta_reduce
  rw [norm_prod, norm_prod, ← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (g := fun e => K * ‖L e (1 / 2 - i + t * I)‖ ^ π.n) (fun _ _ => norm_nonneg _) fun e _ => ?_).trans ?_
  · have := bd e j z.re z.im zj
    rw [re_add_im] at this
    refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hK _ (f2 e)) (by positivity)))
    have := c1 e z.im
    have := c1 e t
    have n1' : (1 : ℝ) ≤ π.n := mod_cast n1
    have b1 : (b (f e).n : ℝ) ≤ b₀ := mod_cast hb₀ _ (f2 e)
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le (z := (i * π.n : ℕ)) (c1 e _) (by push_cast; nlinarith)).trans ?_) (by positivity) (abs_nonneg _)
    rw [Real.rpow_natCast, pow_mul, mul_assoc]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_left (good e) (by positivity))) _
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((slow S _ _ (lc e) z.im t).trans ?_) _
    rw [abs_sub_comm]
    gcongr
    linarith
  · rw [Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ K1 rM) (by positivity)

end GeneralLinearForms.Growth
