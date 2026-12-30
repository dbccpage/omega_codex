import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
section
open Set
namespace LocalFactorsTheory

theorem idem : SelfAdjointIdempotentCoefficient := by
  rintro A H _ _ _ _ _ ρ m l hmul hstar hm hmm hl x ⟨y, hy⟩ hx a
  have h1 : ρ m x = x := by rw [hy, ← LinearMap.comp_apply, ← hmul, hmm]
  have h2 : ρ (m * a * m) x = ρ m (ρ a x) := by simp [hmul, h1]
  rw [← h1, ← hm, hstar, hm, h1, ← h2, hl, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hx]
  simp

theorem sameCoeff : UnitaryEquivOfSameMatrixCoefficient := by
  intro G H₁ H₂ _ _ _ _ _ _ _ ρ₁ ρ₂ x₁ x₂ d₁ d₂ h
  let e₁ := Finsupp.linearCombination ℂ fun g => ρ₁ g x₁
  let e₂ := Finsupp.linearCombination ℂ fun g => ρ₂ g x₂
  have r₁ : DenseRange e₁ := by rwa [← Finsupp.range_linearCombination] at d₁
  have r₂ : DenseRange e₂ := by rwa [← Finsupp.range_linearCombination] at d₂
  have m₁ : ∀ a b x, ρ₁ a (ρ₁ b x) = ρ₁ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have m₂ : ∀ a b x, ρ₂ a (ρ₂ b x) = ρ₂ (a * b) x := fun a b x => by rw [map_mul]; rfl
  have g₁ : ∀ a b, inner ℂ (ρ₁ a x₁) (ρ₁ b x₁) = inner ℂ x₁ (ρ₁ (a⁻¹ * b) x₁) := fun a b => by
    rw [← (ρ₁ a).inner_map_map x₁, m₁]; simp
  have g₂ : ∀ a b, inner ℂ (ρ₂ a x₂) (ρ₂ b x₂) = inner ℂ x₂ (ρ₂ (a⁻¹ * b) x₂) := fun a b => by
    rw [← (ρ₂ a).inner_map_map x₂, m₂]; simp
  have hn : ∀ c, ‖e₂ (LinearEquiv.refl ℂ (G →₀ ℂ) c)‖ = ‖e₁ c‖ := fun c => by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (e₁ c)]
    simp only [e₁, e₂, LinearEquiv.refl_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, g₁, g₂, h]
  let T := (LinearEquiv.refl ℂ (G →₀ ℂ)).extendOfIsometry e₁ e₂ r₁ r₂ hn
  have hT : ∀ c, T (e₁ c) = e₂ c := fun c => LinearEquiv.extendOfIsometry_eq _ _ _ r₁ r₂ hn c
  have hT' : ∀ g, T (ρ₁ g x₁) = ρ₂ g x₂ := fun g => by simpa [e₁, e₂] using hT (Finsupp.single g 1)
  refine ⟨T, fun g x => r₁.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun c => ?_⟩
  rw [hT]
  simp only [e₁, e₂, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    m₁, m₂, hT']

lemma abel (n : ℕ) : ∀ (d H : Fin n → ℝ) (c : ℝ), Antitone H →
    (∀ i, ∑ j, (if j ≤ i then d j else 0) ≤ 0) → (∀ i, c ≤ H i) → ∑ j, d j * H j ≤ c * ∑ j, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro d H c hH hd hc
    have h1 := ih (fun j => d j.castSucc) (fun j => H j.castSucc) (H (Fin.last n))
      (fun a b h => hH (by simpa)) (fun i => by
        simpa [Fin.sum_univ_castSucc, (Fin.castSucc_lt_last i).not_ge] using hd i.castSucc)
      fun i => hH (Fin.le_last _)
    have h2 := hd (Fin.last n)
    simp only [Fin.le_last, if_true] at h2
    have h3 := mul_le_mul_of_nonpos_right (hc (Fin.last n)) h2
    simp only [Fin.sum_univ_castSucc] at *
    linarith

theorem spread : Spread := by
  intro n lam L e π hL hs hneg H hH h0
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set κ := 2 * L / (n * (n + 1))
  have tot : ∑ j : Fin n, ((n : ℝ) - j) = n * (n + 1) / 2 := by
    have : ∀ n : ℕ, ∑ j : Fin n, (j : ℝ) = n * (n - 1) / 2 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring
    rw [Finset.sum_sub_distrib, this]; simp; ring
  have := abel n (fun j => (((e j : ℤ) * lam (π j) : ℤ) : ℝ) + κ * ((n : ℝ) - j)) H 0 hH (fun i => by
    rw [← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.filter_ge_eq_Iic]
    have a1 := hs ((Finset.Iic i).map π.toEmbedding) (fun j => e (π.symm j)) (by simp)
    have a2 : ((∑ j ∈ Finset.Iic i, (e j : ℤ) * lam (π j) : ℤ) : ℝ) < 0 := by exact_mod_cast hneg i
    simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at a1
    rw [abs_of_neg a2, Int.cast_sum] at a1
    have a3 : ∑ j ∈ Finset.Iic i, ((n : ℝ) - j) ≤ n * (n + 1) / 2 := tot ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        sub_nonneg.2 (by exact_mod_cast j.2.le)
    have a4 : κ * (n * (n + 1) / 2) = L := by simp only [κ]; field_simp
    have a5 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ κ by positivity)
    linarith) h0
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, zero_mul] at this
  linarith

end LocalFactorsTheory
end
section
open Complex Set Filter Topology MvPolynomial
namespace LocalFactorsTheory

theorem sepConst : SepConst := by
  intro ι _ σ q hq a b hb Y hY h
  classical
  have hP := hY (∏ v, rename (Sigma.mk v) (a v) - ∏ v, rename (Sigma.mk v) (b v)) fun y hy s => by
    refine congrFun (Continuous.ext_on ((h y hy).dense_compl ℂ) (g := fun _ => 0)
      (f := fun s => eval (fun j : Σ v, σ v => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) _)
      ((MvPolynomial.continuous_eval _).comp (continuous_pi fun j =>
        (q_cont (hq j.1)).comp (by fun_prop))) continuous_const fun s hs => ?_) s
    obtain ⟨w, hw, h1⟩ := not_not.1 hs
    have : ∀ v, eval (powerPoint (q v) fun i => y v i + s) (a v) =
        w v * eval (powerPoint (q v) fun i => y v i + s) (b v) := fun v => by
      obtain ⟨a', b', e, h0, hw⟩ := hw v
      have := congrArg (eval (powerPoint (q v) fun i => y v i + s)) e
      rw [map_mul, map_mul] at this
      rw [hw, div_mul_eq_mul_div, eq_div_iff h0, this]
    simp only [map_sub, map_prod, eval_rename]
    change ∏ v, eval (powerPoint (q v) fun i => y v i + s) (a v) -
      ∏ v, eval (powerPoint (q v) fun i => y v i + s) (b v) = 0
    simp only [this, Finset.prod_mul_distrib, h1, one_mul, sub_self]
  have hx : ∀ x : ∀ v, σ v → ℂ, ∏ v, eval (x v) (a v) = ∏ v, eval (x v) (b v) := fun x => by
    have := congrArg (eval fun j : Σ v, σ v => x j.1 j.2) hP
    simp only [map_sub, map_prod, eval_rename, map_zero] at this
    exact sub_eq_zero.1 this
  have : ∀ v, ∃ x, eval x (b v) ≠ 0 := fun v => by
    by_contra h; push Not at h; exact hb v (MvPolynomial.funext fun x => by simp [h])
  choose x₀ h₀ using this
  have hB : ∏ v, eval (x₀ v) (b v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => h₀ v
  have hA : ∀ v, eval (x₀ v) (a v) ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.1 (hx x₀ ▸ hB) v (Finset.mem_univ v)
  refine ⟨fun v => eval (x₀ v) (a v) / eval (x₀ v) (b v), fun v => MvPolynomial.funext fun x => ?_,
    by rw [Finset.prod_div_distrib, hx, div_self hB]⟩
  have key : ∀ x, eval x (a v) * ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (a w) =
      eval x (b v) * ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (b w) := fun x => by
    have := hx (Function.update x₀ v x)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self] at this
    convert this using 2 <;> exact Finset.prod_congr rfl fun w hw => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  have hA' : ∏ w ∈ Finset.univ.erase v, eval (x₀ w) (a w) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => hA w
  rw [map_mul, eval_C, div_mul_eq_mul_div, eq_div_iff (h₀ v)]
  exact mul_right_cancel₀ hA' (by
    linear_combination eval (x₀ v) (b v) * key x - eval x (b v) * key (x₀ v))

theorem compIndep : CompIndep := by
  intro V _ Comp sc c S₀ hsc hun h
  classical
  choose x₀ h₀ using hsc
  have ind : ∀ v x, c v x = c v (x₀ v) := fun v x => by
    obtain ⟨u, hu⟩ := exists_ne v
    have sub : S₀ ⊆ insert v (insert u S₀) :=
      (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have mv : v ∈ insert v (insert u S₀) := by simp
    have h1 := h _ sub x₀ ⟨u, by simp, h₀ u⟩
    have h2 := h _ sub (Function.update x₀ v x) ⟨u, by simp, by
      rw [Function.update_of_ne hu]; exact h₀ u⟩
    rw [← Finset.mul_prod_erase _ _ mv] at h1 h2
    rw [Function.update_self, Finset.prod_congr rfl fun w hw => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]] at h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)
  have un : ∀ v ∉ S₀, c v (x₀ v) = 1 := fun v hv => by
    obtain ⟨x, hx⟩ := hun v hv; rw [← ind v x, hx]
  refine ⟨fun v => c v (x₀ v), ind, un, ?_⟩
  obtain ⟨u⟩ : Nonempty V := inferInstance
  have := h (insert u S₀) (Finset.subset_insert _ _) x₀ ⟨u, by simp, h₀ u⟩
  rwa [Finset.prod_insert_of_eq_one_if_notMem (un u)] at this

noncomputable def chi (w : ℝ) : Multiplicative ℂ →* ℂ where
  toFun s := cexp (s.toAdd * w)
  map_one' := by simp
  map_mul' a b := by simp [add_mul, exp_add]

lemma exp_indep (W : Finset ℝ) (β : ℝ → ℂ) (h : ∀ s : ℂ, ∑ w ∈ W, cexp (s * w) * β w = 0) :
    ∀ w ∈ W, β w = 0 := by
  have inj : Function.Injective chi := fun a b hab => by
    have := congrArg norm (DFunLike.congr_fun hab (Multiplicative.ofAdd 1))
    simpa [chi, norm_exp] using this
  refine linearIndependent_iff'.1
    ((linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp chi inj) W β (funext fun s => ?_)
  simpa [chi, mul_comm] using h s.toAdd

theorem idealEigen : IdealEigen := by
  intro σ _ ω G Y hG hY f hf hg h0
  classical
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  let m : (σ → ℤ) → (σ → ℂ) → ℂ := fun a z => cexp (∑ i, a i * ω i * z i)
  let wt : (σ → ℤ) → ℝ := fun a => ∑ i, a i * ω i
  let e : ℝ → (σ → ℂ) → ℂ := fun w => ∑ a ∈ c.support with wt a = w, c a • m a
  have hs : (c.sum fun a r => r • m a) = ∑ w ∈ c.support.image wt, e w :=
    (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem wt ha) _).symm
  have eig : ∀ w z (s : ℂ), e w (fun i => z i + s) = cexp (s * w) * e w z := fun w z s => by
    simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← (Finset.mem_filter.1 ha).2, mul_left_comm, ← exp_add]
    simp only [m, wt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; ring_nf
  change (c.sum fun a r => r • m a) ∈ _
  change ∀ g ∈ G, (c.sum fun a r => r • m a) ∘ g = (c.sum fun a r => r • m a) at hg
  change ∀ y ∈ Y, (c.sum fun a r => r • m a) y = 0 at h0
  rw [hs] at hg h0 ⊢
  refine Submodule.sum_mem _ fun w hw => Submodule.subset_span ⟨?_, ?_, ?_, w, eig w⟩
  · exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro g hgG; funext z
    refine sub_eq_zero.1 (exp_indep _ (fun w => e w (g z) - e w z) (fun s => ?_) w hw)
    have := congrFun (hg g hgG) (fun i => z i + s)
    simp only [Function.comp, hG g hgG, Finset.sum_apply, eig] at this
    simp only [mul_sub, Finset.sum_sub_distrib, this, sub_self]
  · intro y hy
    refine exp_indep _ (fun w => e w y) (fun s => ?_) w hw
    simpa only [Finset.sum_apply, eig] using h0 _ (hY y hy s)

end LocalFactorsTheory
end
