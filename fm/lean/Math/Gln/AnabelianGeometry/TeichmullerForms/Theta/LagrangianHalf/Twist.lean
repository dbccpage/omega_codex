import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Power

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series

section mix
variable {ι X Y Z K : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

def mix (E : Matrix ι ι ℤ) : (ι → X) →+ ι → X :=
  .mk' (fun x i => ∑ j, E i j • x j) fun x y => by ext; simp [Finset.sum_add_distrib]

theorem mix_apply (E : Matrix ι ι ℤ) (x : ι → X) (i : ι) : mix E x i = ∑ j, E i j • x j := rfl

theorem map_mix {F : Type*} [FunLike F X Y] [AddMonoidHomClass F X Y] (f : F) (E : Matrix ι ι ℤ)
    (x : ι → X) (i : ι) : f (mix E x i) = mix E (fun j => f (x j)) i := by
  simp [mix_apply]

theorem mix_smul [Semiring K] [Module K X] (E : Matrix ι ι ℤ) (c : K) (x : ι → X) :
    mix E (c • x) = c • mix E x := by
  ext
  simp [mix_apply, Finset.smul_sum, smul_comm c]

theorem mix_mix (E F : Matrix ι ι ℤ) (x : ι → X) : mix E (mix F x) = mix (E * F) x := by
  ext
  simp only [mix_apply, mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem smul_mix (c : ℤ) (E : Matrix ι ι ℤ) (x : ι → X) : mix (c • E) x = c • mix E x := by
  ext
  simp only [mix_apply, Pi.smul_apply, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

theorem one_mix [DecidableEq ι] (x : ι → X) : mix 1 x = x := by ext; simp [mix_apply, one_apply]

theorem mix_eq_mulVec [Ring K] (E : Matrix ι ι ℤ) (x : ι → K) : mix E x = E.map (↑) *ᵥ x := by
  ext
  simp [mix_apply, mulVec, dotProduct]

theorem sum_mix (B : X →+ Y →+ Z) (E : Matrix ι ι ℤ) (x : ι → X) (y : ι → Y) :
    ∑ i, B (x i) (mix E y i) = ∑ i, B (mix Eᵀ x i) (y i) := by
  simpa [mix_apply] using Finset.sum_comm

theorem dotProduct_mix [Ring K] (E : Matrix ι ι ℤ) (x y : ι → K) :
    x ⬝ᵥ mix E y = mix Eᵀ x ⬝ᵥ y := sum_mix (AddMonoidHom.mul (R := K)) E x y

end mix

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] {Q : Matrix n n ℤ} {τ : Matrix n n ℂ}

theorem norm_dotProduct_le (x y : n → ℚ_[p]) : ‖x ⬝ᵥ y‖ ≤ ‖x‖ * ‖y‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ =>
    norm_mul_le_of_le (norm_le_pi_norm x i) (norm_le_pi_norm y i)

theorem norm_mulVec_le {A : Matrix n n ℚ_[p]} (h : ∀ i j, ‖A i j‖ ≤ 1) (x : n → ℚ_[p]) :
    ‖A *ᵥ x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => (norm_dotProduct_le _ x).trans
    (mul_le_of_le_one_left (norm_nonneg x) ((pi_norm_le_iff_of_nonneg zero_le_one).2 (h i)))

theorem norm_eq_max (y : n ⊕ n → ℚ_[p]) : ‖y‖ = max ‖y ∘ Sum.inl‖ ‖y ∘ Sum.inr‖ :=
  congrArg NNReal.toReal (show ‖y‖₊ = max ‖y ∘ Sum.inl‖₊ ‖y ∘ Sum.inr‖₊ from
    eq_of_forall_ge_iff fun r => by simp [pi_nnnorm_le_iff])

theorem integral_combination {x y z : n → ℚ_[p]} (a b : ℚ_[p]) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : z = a • x + b • y) : ‖z‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one] at *
  exact fun i => h ▸ integral_add (integral_mul ha (hx i)) (integral_mul hb (hy i))

theorem pairing_eq_dotProduct (y z : n ⊕ n → ℚ_[p]) :
    pairing y z = y ∘ .inl ⬝ᵥ z ∘ .inr - y ∘ .inr ⬝ᵥ z ∘ .inl := Finset.sum_sub_distrib ..

theorem splitForm_eq_dotProduct (y : n ⊕ n → ℚ_[p]) : splitForm y = y ∘ .inl ⬝ᵥ y ∘ .inr := rfl

def castVec (K : Type*) [Field K] [CharZero K] : (n → awayInt p) →+ n → K :=
  .mk' (fun v i => (v i : ℚ)) fun _ _ => by ext; simp

omit [Fact p.Prime] [Fintype n] in
theorem castVec_smul {K : Type*} [Field K] [CharZero K] (c : awayInt p) (v : n → awayInt p) :
    castVec K (c • v) = ((c : ℚ) : K) • castVec K v := by ext; simp [castVec]

omit [Fact p.Prime] in
theorem castVec_mix {K : Type*} [Field K] [CharZero K] (v : n → awayInt p) :
    castVec K (mix Q v) = mix Q (castVec K v) := by ext; simp [castVec, mix_apply]

omit [Fact p.Prime] in
theorem weight_eq (v : n → awayInt p) : weight τ v = e (castVec ℂ v ⬝ᵥ τ *ᵥ castVec ℂ v / 2) := rfl

def thetaTest (y : n ⊕ n → ℚ_[p]) (v : n → ℚ_[p]) : ℂ :=
  if ‖v + y ∘ Sum.inr‖ ≤ 1 then stdChar p (v ⬝ᵥ y ∘ .inl + splitForm y / 2) else 0

theorem hasSum_thetaTest (hτ : τ ∈ upperHalfSpace n) (y : n ⊕ n → ℚ_[p]) :
    HasSum (fun v : n → awayInt p => weight τ v * thetaTest y (castVec _ v)) (theta τ y) := by
  refine (hasSum_theta_awayInt hτ y).congr_fun fun v => congrArg _
    (if_congr (pi_norm_le_iff_of_nonneg zero_le_one) (congrArg _ ?_) rfl)
  simp only [splitForm, dotProduct, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun i => by simp [castVec]; ring

def halfTest (y : n ⊕ n → ℚ_[p]) (x : (n → ℚ_[p]) × (n → ℚ_[p])) : ℂ :=
  if ‖x.1‖ ≤ 1 ∧ ‖x.2 + y ∘ Sum.inr‖ ≤ 1 then stdChar p (x.1 ⬝ᵥ y ∘ .inl) else 0

def components (Q : Matrix n n ℤ) :
    (n → ℚ_[p]) × (n → ℚ_[p]) →ₗ[ℚ_[p]] (n → ℚ_[p]) × (n → ℚ_[p]) where
  toFun v := ((2 : ℚ_[p])⁻¹ • (v.1 + (root p)⁻¹ • mix Qᵀ v.2), v.1 - (root p)⁻¹ • mix Qᵀ v.2)
  map_add' v w := by ext1 <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> module
  map_smul' c v := by
    ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, mix_smul, RingHom.id_apply] <;> module

theorem components_apply (v : (n → ℚ_[p]) × (n → ℚ_[p])) : components Q v =
    ((2 : ℚ_[p])⁻¹ • (v.1 + (root p)⁻¹ • mix Qᵀ v.2), v.1 - (root p)⁻¹ • mix Qᵀ v.2) := rfl

theorem twist_comp_inl (y : n ⊕ n → ℚ_[p]) : twist Q y ∘ .inl = (root p)⁻¹ • mix Q (y ∘ .inl) := by
  ext
  simp [twist, fromBlocks_mulVec, mix_eq_mulVec]

theorem twist_comp_inr (y : n ⊕ n → ℚ_[p]) : twist Q y ∘ .inr = (root p)⁻¹ • mix Q (y ∘ .inr) := by
  ext
  simp [twist, fromBlocks_mulVec, mix_eq_mulVec]

variable [DecidableEq n]

theorem sum_stdChar_digits {c : ℚ_[p]} (h0 : c ≠ 0) (h1 : ‖c‖ ≤ 1) {ξ : n → ℚ_[p]} (h : ‖c • ξ‖ ≤ 1) :
    ∑ a, stdChar p (ξ ⬝ᵥ digits c a) = if ‖ξ‖ ≤ 1 then (modulus c : ℂ) ^ Fintype.card n else 0 := by
  have hψ := stdChar_isUnramified (p := p)
  have (i : n) : ∑ a : Fin (modulus c), stdChar p (ξ i) ^ (a : ℕ) = if ‖ξ i‖ ≤ 1 then (modulus c : ℂ) else 0 := by
    split_ifs with hi
    · simp [hψ.eq_one_iff.2 hi]
    rw [Fin.sum_univ_eq_sum_range (stdChar p (ξ i) ^ ·), geom_sum_eq (hψ.eq_one_iff.not.2 hi),
      ← hψ.map_natCast_mul, hψ.eq_one_iff.2, sub_self, zero_div]
    rw [norm_mul, norm_modulus h0 h1, ← norm_mul]
    exact (norm_le_pi_norm _ i).trans h
  simp only [dotProduct, digits, hψ.map_sum, mul_comm (ξ _), hψ.map_natCast_mul]
  rw [← Fintype.prod_sum fun i (a : Fin (modulus c)) => stdChar p (ξ i) ^ (a : ℕ)]
  simp only [this, Fintype.prod_ite_zero, pi_norm_le_iff_of_nonneg zero_le_one, Finset.prod_const,
    Finset.card_univ]

namespace IsTwist
variable (hQ : IsTwist p Q)
include hQ

omit [Fact p.Prime] in
theorem transpose : IsTwist p Qᵀ := ⟨hQ.2, hQ.1⟩

omit [Fact p.Prime] in
theorem mix_mix {K : Type*} [Ring K] (x : n → K) : mix Qᵀ (mix Q x) = ((p : K) ^ 4 - 1) • x := by
  rw [Half.mix_mix, hQ.1, smul_mix, one_mix, ← Int.cast_smul_eq_zsmul K]
  simp

theorem mix_mix_padic (x : n → ℚ_[p]) : mix Qᵀ (mix Q x) = (-root p ^ 2) • x := by
  rw [hQ.mix_mix, root_sq, neg_sub]

theorem norm_mix (x : n → ℚ_[p]) : ‖mix Q x‖ = ‖x‖ := by
  have h (Q : Matrix n n ℤ) (x : n → ℚ_[p]) : ‖mix Q x‖ ≤ ‖x‖ :=
    mix_eq_mulVec Q x ▸ norm_mulVec_le (fun _ _ => Padic.norm_int_le_one _) x
  exact (h Q x).antisymm (by simpa [hQ.mix_mix_padic, norm_smul, norm_root] using h Qᵀ (mix Q x))

theorem mix_dotProduct_mix (x y : n → ℚ_[p]) : mix Q x ⬝ᵥ mix Q y = -root p ^ 2 * (x ⬝ᵥ y) := by
  rw [dotProduct_mix, hQ.mix_mix_padic, smul_dotProduct, smul_eq_mul]

theorem norm_twist (y : n ⊕ n → ℚ_[p]) : ‖twist Q y‖ = ‖y‖ := by
  simp [norm_eq_max, twist_comp_inl, twist_comp_inr, norm_smul, norm_root, hQ.norm_mix]

theorem pairing_twist (y z : n ⊕ n → ℚ_[p]) : pairing (twist Q y) (twist Q z) = -pairing y z := by
  have := root_ne_zero p
  simp only [pairing_eq_dotProduct, twist_comp_inl, twist_comp_inr, smul_dotProduct, dotProduct_smul,
    hQ.mix_dotProduct_mix, smul_eq_mul]
  field_simp
  ring

theorem splitForm_twist (y : n ⊕ n → ℚ_[p]) : splitForm (twist Q y) = -splitForm y := by
  have := root_ne_zero p
  simp only [splitForm_eq_dotProduct, twist_comp_inl, twist_comp_inr, smul_dotProduct, dotProduct_smul,
    hQ.mix_dotProduct_mix, smul_eq_mul]
  field_simp

theorem injective_components : Function.Injective (components (p := p) Q) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h
  have : v.1 = 0 := by linear_combination (norm := module) h₁ + (2 : ℚ_[p])⁻¹ • h₂
  refine Prod.ext this (norm_eq_zero.1 ?_)
  rw [← hQ.transpose.norm_mix]
  simpa [this, root_ne_zero] using h₂

theorem onGraph_comp (g : (n ⊕ n → ℚ_[p]) ≃ₗᵢ[ℚ_[p]] n ⊕ n → ℚ_[p])
    (hg : ∀ y, twist Q (g y) = g (twist Q y)) (y) :
    onGraph Q (fun z => theta τ (g z)) y = onGraph Q (theta τ) (g y) := by
  have ht := isTiling_digits (d := n ⊕ n) two_ne_zero (norm_two_le p)
  simp only [onGraph, ← hg, g.map_smul, g.map_add]
  refine ((ht.map g.toAddMonoidHom g.norm_map g.surjective).vadd (g y)).sum_eq (ht.vadd (g y))
    (F := fun z => theta τ ((2 : ℚ_[p])⁻¹ • z) * theta τ (twist Q ((2 : ℚ_[p])⁻¹ • z))) fun a b h => ?_
  have hm : ‖(2 : ℚ_[p])⁻¹ • (a - b)‖ ≤ 1 := by
    rwa [norm_smul, norm_inv, inv_mul_le_one₀ (by simp)]
  rw [← add_sub_cancel b a, smul_add, map_add, theta_add_integral _ _ hm,
    theta_add_integral _ _ ((hQ.norm_twist _).trans_le hm), hQ.pairing_twist, hQ.splitForm_twist,
    mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← neg_add, neg_div, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul]

theorem thetaTest_mul (y : n ⊕ n → ℚ_[p]) (v w : n → ℚ_[p]) :
    thetaTest ((2 : ℚ_[p])⁻¹ • y) v * thetaTest (twist Q ((2 : ℚ_[p])⁻¹ • y)) w =
      letI x := components Q (v, w)
      if ‖x.1 + (2 : ℚ_[p])⁻¹ • (x.2 + y ∘ Sum.inr)‖ ≤ 1 ∧ ‖x.1 - (2 : ℚ_[p])⁻¹ • (x.2 + y ∘ Sum.inr)‖ ≤ 1
        then stdChar p (x.1 ⬝ᵥ y ∘ .inl) else 0 := by
  have := root_ne_zero p
  rw [thetaTest, thetaTest, ite_zero_mul_ite_zero, ← AddChar.map_add_eq_mul, hQ.splitForm_twist]
  simp only [twist_comp_inl, twist_comp_inr, Pi.smul_comp, components_apply]
  refine if_congr (and_congr (iff_of_eq ?_) (iff_of_eq ?_)) (congrArg _ ?_) rfl
  · congr 2
    module
  · rw [← hQ.transpose.norm_mix, ← one_mul ‖mix _ _‖, ← show ‖(root p)⁻¹‖ = 1 by simp [norm_root],
      ← norm_smul, map_add, mix_smul, hQ.mix_mix_padic]
    congr 2
    match_scalars <;> field_simp <;> ring
  · simp only [dotProduct_smul, dotProduct_mix, smul_dotProduct, add_dotProduct, smul_eq_mul]
    ring

theorem sum_thetaTest_mul (y : n ⊕ n → ℚ_[p]) (v w : n → ℚ_[p]) :
    ∑ a, thetaTest ((2 : ℚ_[p])⁻¹ • (y + digits 2 a)) v *
      thetaTest (twist Q ((2 : ℚ_[p])⁻¹ • (y + digits 2 a))) w =
      (modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card n * halfTest y (components Q (v, w)) := by
  simp only [hQ.thetaTest_mul]
  obtain ⟨ξ, x⟩ := components Q (v, w)
  set C : ℂ := if ‖ξ‖ ≤ 1 then (modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card n * stdChar p (ξ ⬝ᵥ y ∘ .inl)
    else 0 with hC
  have key (z : n → ℚ_[p]) : ∑ b, (if ‖ξ + z‖ ≤ 1 ∧ ‖ξ - z‖ ≤ 1 then
      stdChar p (ξ ⬝ᵥ (y ∘ .inl + digits 2 b)) else 0) = if ‖z‖ ≤ 1 then C else 0 := by
    have hiff (hξ : ‖ξ‖ ≤ 1) : ‖z‖ ≤ 1 ↔ ‖ξ + z‖ ≤ 1 ∧ ‖ξ - z‖ ≤ 1 :=
      ⟨fun h => ⟨integral_combination 1 1 hξ h (by simp) (by simp) (by module),
        integral_combination 1 (-1) hξ h (by simp) (by simp) (by module)⟩,
        fun h => integral_combination (-1) 1 hξ h.1 (by simp) (by simp) (by module)⟩
    by_cases h : ‖ξ + z‖ ≤ 1 ∧ ‖ξ - z‖ ≤ 1
    · simp only [ite_eq_left h, dotProduct_add, AddChar.map_add_eq_mul, ← Finset.mul_sum]
      rw [sum_stdChar_digits two_ne_zero (norm_two_le p)
        (integral_combination 1 1 h.1 h.2 (by simp) (by simp) (by module))]
      by_cases hξ : ‖ξ‖ ≤ 1
      · rw [ite_eq_left ((hiff hξ).2 h), hC, ite_eq_left hξ, ite_eq_left hξ, mul_comm]
      · simp [hC, hξ]
    · by_cases hξ : ‖ξ‖ ≤ 1
      · simp [h, hiff hξ]
      · simp [h, hC, hξ]
  rw [← (Equiv.sumArrowEquivProdArrow _ _ _).symm.sum_comp, Fintype.sum_prod_type_right]
  refine (Fintype.sum_congr _ _ fun a => (key ((2 : ℚ_[p])⁻¹ • (x + (y ∘ .inr + digits 2 a)))).trans
    (if_congr ?_ rfl rfl)).trans (((isTiling_digits two_ne_zero (norm_two_le p)).sum_ite
      (F := fun _ => C) (fun _ _ _ => rfl) (-(x + y ∘ .inr))).trans ?_)
  · rw [norm_smul, norm_inv, inv_mul_le_one₀ (by simp), ← neg_add', norm_neg, add_assoc]
  · simp only [Set.indicator, mem_closedBall_zero_iff, norm_neg, halfTest, hC]
    split_ifs <;> simp_all

end IsTwist

def pairWeight (τ : Matrix n n ℂ) (v : (n → awayInt p) × (n → awayInt p)) : ℂ :=
  weight τ v.1 * weight τ v.2

def position (Q : Matrix n n ℤ) : (n → awayInt p) × (n → awayInt p) →+ (n → ℚ_[p]) × (n → ℚ_[p]) :=
  (components Q).toAddMonoidHom.comp ((castVec _).prodMap (castVec _))

omit [DecidableEq n] in
theorem position_apply (v : (n → awayInt p) × (n → awayInt p)) :
    position Q v = components Q (castVec _ v.1, castVec _ v.2) := rfl

omit [DecidableEq n] in
theorem hasSum_theta_mul_theta (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℚ_[p]) :
    HasSum (fun v => pairWeight (p := p) τ v * (thetaTest y (castVec _ v.1) * thetaTest z (castVec _ v.2)))
      (theta τ y * theta τ z) :=
  (hasSum_mul (hasSum_thetaTest hτ y) (hasSum_thetaTest hτ z)).congr_fun fun _ => mul_mul_mul_comm ..

theorem IsTwist.hasSum_onGraph (hQ : IsTwist p Q) (hτ : τ ∈ upperHalfSpace n) (y : n ⊕ n → ℚ_[p]) :
    HasSum (fun v => pairWeight τ v * halfTest y (position Q v))
      (((modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card n)⁻¹ * onGraph Q (theta τ) y) := by
  refine ((hasSum_sum fun a _ => hasSum_theta_mul_theta hτ _ _).mul_left _).congr_fun fun v => ?_
  rw [← Finset.mul_sum, hQ.sum_thetaTest_mul, mul_left_comm, inv_mul_cancel_left₀ (NeZero.ne _),
    position_apply]

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
