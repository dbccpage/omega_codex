import Gln.AbelianVarieties.EffectiveTheta.Theta.Algebraic
import Gln.AbelianVarieties.EffectiveTheta.Theta.Derivatives

namespace ThetaBound

open AnalyticThetaSeries.K AnalyticThetaSeries.K.ThetaTorsionValues Matrix Complex Topology

def NullPointsExist : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (NullPoint g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : NullPoint g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def half (s t : Fin 2) : ThetaIndex Unit 2 := (fun _ => s, fun _ => t)

noncomputable def jacobi (s t : Fin 2) (τ : ℂ) : ℂ := ThetaSeriesValue (diagonal fun _ : Unit => τ) (pt (half s t))

variable {τ : ℂ}

theorem point_neg_odd {Ω : Matrix Unit Unit ℂ} (h : InSiegelHalfSpace₂ Ω) (x : V Unit) :
    point 2 Ω (-x) (half 1 1) = -point 2 Ω x (half 1 1) := by
  have e : x + pt (half 1 1) = -(-x + pt (half 1 1)) + lat (1, 1) := by ext <;> simp [half, pt, lat] <;> ring
  rw [point_eq_tr h, point_eq_tr h, tr, tr, e, thetaSeriesValue_add_lat h, Th_neg, ← ex_int, ← ex_add, ← mul_assoc, ← ex_add,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← ex_int, ← ex_add, ex_congr (-1)]
  simp [sym, half, pt, lat, dotProduct]
  ring

theorem jacobi_pow_four (h : 0 < τ.im) : jacobi 1 1 τ = 0 ∧ jacobi 0 0 τ ^ 4 = jacobi 1 0 τ ^ 4 + jacobi 0 1 τ ^ 4 := by
  have h₁ := siegel_diagonal (ν := Unit) h
  have e : jacobi 1 1 τ = 0 := by
    have := point_neg_odd h₁ 0
    rw [neg_zero, point_eq_tr h₁, tr, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (ex_ne _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := exists_pow_four h₁
  have e₁ := hc (half 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * jacobi 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (pt (half 1 1)) (lat (up (half s t)))) *
    (ex ((up (half s t)).1 ⬝ᵥ (up (half s t)).2 : ℤ) * jacobi s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using ex_int 1
  have m : ex (-1) = -1 := by simpa using ex_int (-1)
  simp [e, sym, half, pt, lat, up, dotProduct, ex_zero, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem jacobi_eq (s : Fin 2) : jacobi s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [jacobi, ← jet_none (isSymm_diagonal _), jet]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [half, pt, cx, dotProduct, mulVec]
  ring

theorem jacobi_add_two (s : Fin 2) : jacobi s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * jacobi s 0 τ := by
  rw [jacobi_eq, jacobi_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← ex_add]
  exact ex_congr (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem jacobi_I_ne_zero (s : Fin 2) : jacobi s 0 I ≠ 0 := by
  have h := summable_norm_jet (siegel_diagonal (ν := Unit) (τ := I) (by simp)).2 (pt (half s 0)) none
  simp only [Option.elim, one_mul, norm_term] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [jacobi_eq, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [half, pt, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem analyticOnNhd_jacobi (s t : Fin 2) : AnalyticOnNhd ℂ (jacobi s t) {τ | 0 < τ.im} := by
  have := analyticOnNhd_jet (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (siegel_diagonal h).2) (pt (half s t)) none
  simp only [jet_none (isSymm_diagonal _)] at this
  exact this

theorem ratio_mem_nhds : (fun τ => jacobi 1 0 τ / jacobi 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (jacobi 1 0 I / jacobi 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analyticOnNhd_jacobi
  have n := jacobi_I_ne_zero
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := jacobi 1 0 I / jacobi 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [jacobi_add_two] at e₁
  obtain ⟨k, hk⟩ := exists_int_of_ex_two_mul_eq_one (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [ex_zero, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem dense_isAlgebraic : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem exists_nullPoint_diagonal (h : 0 < τ.im) (alg : IsAlgebraic ℚ (jacobi 1 0 τ / jacobi 0 0 τ))
    (ne : (jacobi 1 0 τ / jacobi 0 0 τ) ^ 5 ≠ jacobi 1 0 τ / jacobi 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : NullPoint g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := siegel_diagonal (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := jacobi_pow_four h
  obtain ⟨n₁, n₀⟩ : jacobi 1 0 τ ≠ 0 ∧ jacobi 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (jacobi 0 1 τ / jacobi 0 0 τ) ^ 4 = 1 - (jacobi 1 0 τ / jacobi 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (jacobi s t τ / jacobi 0 0 τ) ∧ (jacobi s t τ = 0 → half s t = half 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination jacobi 1 0 τ / jacobi 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := isAlgebraic_nulls h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = half 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ point_neg_odd h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := exists_prod_eq (ν := Fin g) h
  let y := fun b : ThetaIndex (Fin g) M => ∏ i, nulls M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / jacobi 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (ex_alg (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    siegel_diagonal h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, jacobi 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [nulls, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem exists_ratio_notMem {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ jacobi 0 0 τ ≠ 0 ∧
    jacobi 1 0 τ / jacobi 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : NullPoint g M L), z.Ω = diagonal fun _ => τ := by
  have bad : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((dense_isAlgebraic.sdiff_finite bad).sdiff_finite hS).inter_nhds_nonempty ratio_mem_nhds
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => exists_nullPoint_diagonal h alg ne g⟩

theorem nullPointsExist : NullPointsExist := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := exists_ratio_notMem Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := exists_ratio_notMem hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, κ₀, hκ⟩ := z.represents
  obtain ⟨c, c₀, hc⟩ := exists_prod_eq (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (jacobi s 0 τ * ∏ _ : Fin g, jacobi 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, nulls, hc, Fin.prod_univ_succ]
    simp [jacobi, pt, half, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ κ₀, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end ThetaBound
