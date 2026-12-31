import Gln.AnabelianGeometry.TeichmullerForms.Siegel.WeylOperators
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Siegel.Theta Approximation Series Weyl

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}

theorem standardTheta_eq_theta {ν : ℤ_[p]} (hψ : ∀ t, ψ t = stdChar p (ν * t)) (τ : Matrix n n ℂ)
    (y : n ⊕ n → ℚ_[p]) : standardTheta ψ τ y = theta τ (act (fromBlocks (ν • 1) 0 0 1) y) := by
  have : act (fromBlocks (ν • 1) 0 0 1) y = Sum.elim (fun i => ν * y (.inl i)) fun i => y (.inr i) := by
    ext (i | i) <;> simp [act_eq, fromBlocks_map, fromBlocks_mulVec, smul_one_eq_diagonal,
      show PadicInt.Coe.ringHom ν = ν from rfl]
  simp only [this, standardTheta, theta, hψ, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum,
    mul_left_comm (ν : ℚ_[p])]

theorem IsUnramifiedChar.isThetaNull (hψ : IsUnramifiedChar ψ) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) : IsThetaNull ψ (standardTheta ψ τ) :=
  let ⟨ν, h⟩ := hψ
  ⟨τ, _, hτ, ⟨ν, isSimilitude_diagonal ν, h⟩, 1, fun y => by rw [one_mul, standardTheta_eq_theta h]⟩

theorem IsThetaNull.frequently_comp_act_eq (h : IsThetaNull ψ ϑ) : ∃ᶠ u in 𝓝 1, IsSimilitude 1 u ∧
    ∃ τ ∈ upperHalfSpace n, ∃ κ : ℂ, ∀ y, ϑ (act u y) = κ * standardTheta ψ τ y := by
  obtain ⟨τ, u, hτ, ⟨ν, hu, hψ⟩, κ, h⟩ := h
  have hD := isSimilitude_diagonal (n := n) ν
  simp only [standardTheta_eq_theta hψ]
  generalize fromBlocks ((ν : ℤ_[p]) • 1 : Matrix n n ℤ_[p]) 0 0 (1 : Matrix n n ℤ_[p]) = D at hD ⊢
  have _ := hu.isUnit.invertible
  have _ := hD.isUnit.invertible
  have hc : Tendsto (fun γ => u⁻¹ * (γ * D)) (𝓝 (u * D⁻¹)) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine frequently_iff.2 fun {U} hU => ?_
  obtain ⟨γ, hγ, hγU⟩ := IsSimilitude.exists_int_near (by simpa using hu.mul hD.inv) (mem_map.1 (hc hU))
  have _ := hγ.isUnit.invertible
  obtain ⟨hτ', κ', hκ', -, -, H⟩ := transformation p n γ⁻¹ hγ.inv τ hτ
  refine ⟨_, hγU, by simpa using hu.inv.mul ((hγ.map (Int.castRingHom _)).mul hD), _, hτ', κ / κ',
    fun y => ?_⟩
  have hinv (z : n ⊕ n → ℚ_[p]) : γ⁻¹.map (↑) *ᵥ act (γ.map (↑)) z = z := by
    change γ⁻¹.map (Int.castRingHom _) *ᵥ γ.map (Int.castRingHom _) *ᵥ z = z
    rw [mulVec_mulVec, ← Matrix.map_mul]
    simp
  rw [← hinv (act D y), H, h, ← act_mul, mul_inv_cancel_left_of_invertible, act_mul]
  field_simp

theorem IsThetaNull.exists_comp_act_eq (h : IsThetaNull ψ ϑ) : ∃ τ ∈ upperHalfSpace n, ∃ (κ : ℂ) (u : _),
    IsSimilitude 1 u ∧ ∀ y, ϑ (act u y) = κ * standardTheta ψ τ y :=
  let ⟨u, hu, τ, hτ, κ, h⟩ := h.frequently_comp_act_eq.exists
  ⟨τ, hτ, κ, u, hu, h⟩

theorem IsThetaNull.exists_eq_on_ball (h : IsThetaNull ψ ϑ) (r : ℝ) : ∃ τ ∈ upperHalfSpace n, ∃ κ : ℂ,
    ∀ y, ‖y‖ ≤ r → ϑ y = κ * standardTheta ψ τ y := by
  have : ∀ᶠ u in 𝓝 1, ∀ y ∈ Metric.closedBall 0 r, ϑ (act u y) = ϑ y := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have hy := (locallyConstant h).eventually_eq y
    filter_upwards [(tendsto_act y).eventually hy, (continuous_snd.tendsto _).eventually hy] with x h₁ h₂
    rw [h₁, h₂]
  obtain ⟨u, ⟨-, τ, hτ, κ, h⟩, hu⟩ := (h.frequently_comp_act_eq.and_eventually this).exists
  exact ⟨τ, hτ, κ, fun y hy => by rw [← h, hu y (by simpa)]⟩

@[elab_as_elim]
theorem IsThetaNull.standard_induction {P : ((n ⊕ n → ℚ_[p]) → ℂ) → Prop} (ϑ : (n ⊕ n → ℚ_[p]) → ℂ)
    (h : IsThetaNull ψ ϑ) (hP : IsClosed {ϑ | P ϑ})
    (H : ∀ τ ∈ upperHalfSpace n, ∀ κ : ℂ, P (κ • standardTheta ψ τ)) : P ϑ := by
  choose τ hτ κ h using h.exists_eq_on_ball
  exact hP.mem_of_tendsto (b := atTop) (f := fun r => κ r • standardTheta ψ (τ r))
    (tendsto_pi_nhds.2 fun y => tendsto_const_nhds.congr' ((eventually_ge_atTop ‖y‖).mono fun r => h r y))
    (.of_forall fun r => H _ (hτ r) _)

theorem descend_standardTheta (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t)) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) :
    descend ψ (standardTheta ψ τ) = standardTheta ψ (((p : ℂ) ^ 2)⁻¹ • τ) := by
  replace hψ : IsUnramifiedChar ψ := hψ
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  ext y
  rw [descend, hψ.eq_withChar (standardTheta ψ _) y]
  refine congrArg _ ((hasSum_sum fun j _ => hasSum_withChar hψ hτ _ _).unique
    ((hasSum_withChar_scale hψ (inv_sq_smul_mem hτ) _ _).congr_fun fun v => ?_))
  rw [smul_inv_smul₀ (NeZero.ne _), ← Finset.mul_sum, testFunction_eq_prod hψ,
    ← Finset.prod_congr rfl fun i _ => sum_residues (pow_one p).symm _ _, Fintype.prod_sum]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [testFunction_eq_prod hψ]
  refine Finset.prod_congr rfl fun i _ =>
    congrArg₂ (fun s t : ℚ_[p] => if ‖s‖ ≤ 1 then ψ t else 0) ?_ (by ring)
  field_simp
  ring

theorem ascend_standardTheta (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t)) {τ : Matrix n n ℂ}
    (hτ : τ ∈ upperHalfSpace n) (y : n ⊕ n → ℚ_[p]) :
    ascend ψ (standardTheta ψ τ) y = p ^ Fintype.card n * standardTheta ψ ((p : ℂ) ^ 2 • τ) y := by
  replace hψ : IsUnramifiedChar ψ := hψ
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have key (x a b : ℚ_[p]) : (p : ℂ) * (if ‖x - -a‖ ≤ 1 then ψ (x * b) else 0) = ∑ j : ZMod p,
      ψ (a * j.val) * if ‖p * x - -(p * a)‖ ≤ 1 then ψ (p * x * ((b + j.val) / p)) else 0 := by
    simp only [sub_neg_eq_add, ← mul_add]
    by_cases h : ‖p * (x + a)‖ ≤ 1
    · rw [mul_ite_zero, ← ite_zero_mul, ← hψ.sum_eq h, Finset.sum_mul]
      simp only [h, ite_true, ← hψ.map_add]
      exact Finset.sum_congr rfl fun j _ => congrArg ψ (by field_simp; ring)
    · simp only [h, mt (integral_mul (integral_natCast p)) h, ite_false, mul_zero, Finset.sum_const_zero]
  rw [ascend, hψ.eq_withChar (standardTheta ψ _) y, mul_left_comm]
  refine congrArg _ ((hasSum_sum fun j _ => (hasSum_withChar_scale hψ hτ _ _).mul_left _).unique
    (((hasSum_withChar hψ (sq_smul_mem hτ) _ _).mul_left _).congr_fun fun v => ?_))
  simp only [mul_left_comm _ (weight _ v), ← Finset.mul_sum, testFunction_eq_prod hψ, hψ.map_sum,
    ← Finset.card_univ, Finset.pow_card_mul_prod, key, Fintype.prod_sum, ← Finset.prod_mul_distrib]

theorem exists_standardTheta_add (hψ : ∃ ν : ℤ_[p]ˣ, ∀ t, ψ t = stdChar p ((ν : ℤ_[p]) * t)) (M : Matrix n n ℤ) :
    ∃ u, IsSimilitude 1 u ∧ ∀ τ : Matrix n n ℂ,
      standardTheta ψ τ ∘ act u = standardTheta ψ (τ + (M + Mᵀ).map (↑)) := by
  obtain ⟨ν, hψ⟩ := hψ
  obtain ⟨c, hc⟩ := ν.isUnit.dvd (a := -1)
  have hc' : (-1 : ℚ_[p]) = (ν : ℤ_[p]) * (c : ℚ_[p]) := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc
  have sym {R : Type} [CommRing R] (x y : n → R) :
      x ⬝ᵥ (M + Mᵀ).map (↑) *ᵥ y = x ⬝ᵥ M.map (↑) *ᵥ y + y ⬝ᵥ M.map (↑) *ᵥ x := by
    rw [Matrix.map_add _ Int.cast_add, add_mulVec, dotProduct_add, transpose_map, mulVec_transpose,
      dotProduct_mulVec y, dotProduct_comm x (y ᵥ* _)]
  have hp (y z : n ⊕ n → ℤ_[p]) : pairing y z = z ∘ .inr ⬝ᵥ y ∘ .inl - y ∘ .inr ⬝ᵥ z ∘ .inl := by
    simp [pairing, dotProduct, mul_comm]
  have hq (y : n ⊕ n → ℤ_[p]) : splitForm y = y ∘ .inr ⬝ᵥ y ∘ .inl := dotProduct_comm _ _
  refine ⟨fromBlocks 1 (c • (M + Mᵀ).map (↑)) 0 1,
    ⟨fun y z => ?_, fun y => ⟨c * (y ∘ .inr ⬝ᵥ M.map (↑) *ᵥ y ∘ .inr), ?_⟩⟩, fun τ => funext fun y => ?_⟩
  iterate 2
    simp only [hp, hq, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec,
      zero_add, dotProduct_add, smul_mulVec, dotProduct_smul, sym, smul_eq_mul, Units.val_one]
    ring
  obtain ⟨b, a, rfl⟩ : ∃ b a, y = Sum.elim b a := ⟨_, _, (Sum.elim_comp_inl_inr y).symm⟩
  have hu : act (fromBlocks 1 (c • (M + Mᵀ).map (↑)) 0 1) (Sum.elim b a) =
      Sum.elim (b + (c : ℚ_[p]) • (M + Mᵀ).map (↑) *ᵥ a) a := by
    have : (c • (M + Mᵀ).map (Int.cast : ℤ → ℤ_[p])).map PadicInt.Coe.ringHom =
      (c : ℚ_[p]) • (M + Mᵀ).map (Int.cast : ℤ → ℚ_[p]) := rfl
    simp [act_eq, fromBlocks_map, fromBlocks_mulVec, this, smul_mulVec]
  have key (v : n → ℚ) (hv : ∀ i, v i ∈ awayInt p) (ha : ∀ i, ‖v i + a i‖ ≤ 1) :
      ψ (((fun i => (v i : ℚ_[p])) + (2⁻¹ : ℚ_[p]) • a) ⬝ᵥ (c : ℚ_[p]) • (M + Mᵀ).map (↑) *ᵥ a) =
        e ((fun i => (v i : ℂ)) ⬝ᵥ (M + Mᵀ).map (↑) *ᵥ (fun i => (v i : ℂ)) / 2) := by
    have cast (K : Type) [Field K] [CharZero K] : ((v ⬝ᵥ M.map (↑) *ᵥ v : ℚ) : K) =
        (fun i => (v i : K)) ⬝ᵥ M.map (↑) *ᵥ fun i => (v i : K) := by simp [dotProduct, mulVec]
    rw [hψ, sym, add_self_div_two, ← cast]
    refine stdChar_eq (sum_mem fun i _ => mul_mem (hv i) (sum_mem fun j _ =>
      mul_mem (intCast_mem _ _) (hv j))) ?_
    rw [cast, norm_sub_rev, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← hc']
    refine integral_of_eq (x := ((fun i => (v i : ℚ_[p])) + a) ⬝ᵥ M.map (↑) *ᵥ ((fun i => (v i : ℚ_[p])) + a))
      (integral_sum fun i => integral_mul (ha i) (integral_sum fun j =>
        integral_mul (Padic.norm_int_le_one _) (ha j))) ?_
    simp only [add_dotProduct, smul_dotProduct, mulVec_add, dotProduct_add, smul_eq_mul]
    rw [sym, sym]
    ring
  simp only [Function.comp_apply, hu, standardTheta, Sum.elim_inl, Sum.elim_inr]
  refine tsum_congr fun m => ?_
  rw [add_mulVec, dotProduct_add, add_div, e_add, ← key _ (fun i => sub_mem (intCast_mem _ _) (fract_mem _))
    fun i => integral_of_eq (integral_add (Padic.norm_int_le_one (m i)) (norm_sub_fract (a i)))
      (by push_cast; ring), mul_assoc, ← IsUnramifiedChar.map_add ⟨ν, hψ⟩]
  refine congrArg (_ * ψ ·) ((Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem IsThetaNull.sum_weylOperator (h : IsThetaNull ψ ϑ) {J : Type} [Fintype J] (m : J → n ⊕ n → ℚ_[p])
    {g : Matrix (n ⊕ n) (n ⊕ n) ℚ_[p]} (hg : g ∈ isometries n ℚ_[p]) (H : ∀ τ ∈ upperHalfSpace n,
      IsThetaNull ψ fun y => ∑ j, weylOperator ψ (m j) (standardTheta ψ τ) (g *ᵥ y)) :
    IsThetaNull ψ fun y => ∑ j, weylOperator ψ (m j) ϑ (g *ᵥ y) := by
  obtain ⟨g', hg', h₁, h₂⟩ := exists_inverse hg
  have hc := ((tendsto_coe (p := p)).mul_const g).const_mul g'
  rw [one_mul, h₂] at hc
  have hm (j : J) : ∀ᶠ u in 𝓝 1, weylOperator ψ (act u (m j)) ϑ = weylOperator ψ (m j) ϑ :=
    ((tendsto_act (m j)).eventually (h.eventually_weylOperator_eq _)).curry_nhds.mono
      fun _ h => h.self_of_nhds
  obtain ⟨u, ⟨hu, τ, hτ, κ, h⟩, hm, hv⟩ := (h.frequently_comp_act_eq.and_eventually
    ((eventually_all.2 hm).and (hc.eventually eventually_isSimilitude))).exists
  obtain ⟨v, hv, huv⟩ := hv (mul_mem hg' (mul_mem (coe_mem hu) hg))
  have _ := hv.isUnit.invertible
  convert ((H τ hτ).const_mul κ).comp_act (u := v⁻¹) hv.inv using 2 with y
  have hy (z : n ⊕ n → ℚ_[p]) : g *ᵥ act v z = act u (g *ᵥ z) := by
    simp [act_eq, ← huv, ← mul_assoc, h₁]
  specialize hy (act v⁻¹ y)
  rw [← act_mul, mul_inv_of_invertible, show act 1 y = y by simp [act_eq]] at hy
  rw [Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hm, hy]
  refine (weylOperator_comp (coe_mem hu) _ _ _).symm.trans ?_
  rw [weylOperator, weylOperator, mul_left_comm, ← h]
  rfl

protected theorem IsThetaNull.descend (h : IsThetaNull ψ ϑ) : IsThetaNull ψ (descend ψ ϑ) := by
  have hψ := h.isUnramifiedChar
  rw [descend_eq_sum hψ]
  refine h.sum_weylOperator _ (dilation_mem (NeZero.ne _)) fun τ hτ => ?_
  rw [← descend_eq_sum hψ, descend_standardTheta hψ hτ]
  exact hψ.isThetaNull (inv_sq_smul_mem hτ)

protected theorem IsThetaNull.ascend (h : IsThetaNull ψ ϑ) : IsThetaNull ψ (ascend ψ ϑ) := by
  have hψ := h.isUnramifiedChar
  rw [ascend_eq_sum hψ]
  refine h.sum_weylOperator _ (dilation_mem (inv_ne_zero (NeZero.ne _))) fun τ hτ => ?_
  rw [← ascend_eq_sum hψ, funext (ascend_standardTheta hψ hτ)]
  exact (hψ.isThetaNull (sq_smul_mem hτ)).const_mul _

theorem IsThetaNull.descend_ascend (h : IsThetaNull ψ ϑ) (y : n ⊕ n → ℚ_[p]) :
    descend ψ (ascend ψ ϑ) y = p ^ Fintype.card n * ϑ y := by
  have hψ := h.isUnramifiedChar
  refine standard_induction ϑ h (isClosed_eq ?_ (by fun_prop)) fun τ hτ κ => ?_
  · simp only [descend, ascend, withChar]
    fun_prop
  have : ascend ψ (standardTheta ψ τ) = (p : ℂ) ^ Fintype.card n • standardTheta ψ ((p : ℂ) ^ 2 • τ) :=
    funext (ascend_standardTheta hψ hτ)
  simp only [ascend_smul, this, descend_smul, descend_standardTheta hψ (sq_smul_mem hτ),
    inv_smul_smul₀ (NeZero.ne ((p : ℂ) ^ 2)), Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem IsThetaNull.ascend_descend (h : IsThetaNull ψ ϑ) (y : n ⊕ n → ℚ_[p]) :
    ascend ψ (descend ψ ϑ) y = p ^ Fintype.card n * ϑ y := by
  have hψ := h.isUnramifiedChar
  refine standard_induction ϑ h (isClosed_eq ?_ (by fun_prop)) fun τ hτ κ => ?_
  · simp only [descend, ascend, withChar]
    fun_prop
  simp only [ascend_smul, descend_smul, descend_standardTheta hψ hτ, Pi.smul_apply, smul_eq_mul,
    ascend_standardTheta hψ (inv_sq_smul_mem hτ), smul_inv_smul₀ (NeZero.ne ((p : ℂ) ^ 2)), mul_left_comm]

end MainClauses.AnabelianReciprocity.Forms.Siegel
