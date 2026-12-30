import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Twist

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Half
open Matrix Siegel Series

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] {Q : Matrix n n ℤ} {τ : Matrix n n ℂ} {c : ℕ}

theorem isHalf_comp {δ : ℚ_[p]} {ι : (n → ℚ_[p]) →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]} (h : IsHalf δ ι)
    (g : (n → ℚ_[p]) ≃ₗᵢ[ℚ_[p]] n → ℚ_[p]) : IsHalf δ (ι ∘ₗ g.toLinearMap) := by
  let f := g.toLinearMap.dualMap.restrictScalars ℚ
  refine ⟨fun y => (h.norm_eq _).trans (g.norm_map y), fun _ _ => h.pairing_eq _ _,
    fun y hy => h.even _ ((g.norm_map y).trans_le hy),
    h.independent.map_injOn f (LinearMap.dualMap_injective_of_surjective g.surjective).injOn, ?_⟩
  rw [show Nil.coordSpan (ι ∘ₗ g.toLinearMap) = (Nil.coordSpan ι).map f by
    rw [Nil.coordSpan, Nil.coordSpan, Submodule.map_span, ← Set.range_comp]; rfl]
  rintro _ ⟨ξ, hξ, rfl⟩
  exact ⟨_, h.smul_mem ξ hξ, rfl⟩

theorem one_lt_pow_four : (1 : ℚ) < p ^ 4 := one_lt_pow₀ (by exact_mod_cast hp.out.one_lt) (by norm_num)

theorem eq_zero_of_add_div_root {a b : ℚ} (h : (a : ℚ_[p]) + (root p)⁻¹ * b = 0) : a = 0 ∧ b = 0 := by
  have := root_ne_zero p
  have hb : (b : ℚ_[p]) = -a * root p := by field_simp at h; linear_combination h
  have h2 : b ^ 2 + (p ^ 4 - 1) * a ^ 2 = 0 := Rat.cast_injective (α := ℚ_[p]) (by
    push_cast [hb]; linear_combination (a : ℚ_[p]) ^ 2 * root_sq p)
  have hpos := sub_pos.2 (one_lt_pow_four (p := p))
  simpa [hpos.ne', and_comm] using (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h2

theorem independent_and_smul_mem {ι : (n → ℚ_[p]) →ₗ[ℚ_[p]] n ⊕ n → ℚ_[p]}
    (T : (n ⊕ n → ℚ) →ₗ[ℚ] n ⊕ n → ℚ) (hT : ∀ g, T g = 0 → g = 0)
    (h : ∀ (g : n ⊕ n → ℚ) y, (fun i => (g i : ℚ_[p])) ⬝ᵥ ι y =
      (fun i => (T g (.inl i) : ℚ_[p]) + (root p)⁻¹ * T g (.inr i)) ⬝ᵥ y) :
    LinearIndependent ℚ (fun i => LinearMap.proj i ∘ₗ ι) ∧
      ∀ ξ ∈ Nil.coordSpan ι, weilUnit p • ξ ∈ Nil.coordSpan ι := by
  have hsum (g : n ⊕ n → ℚ) (y) :
      (∑ i, g i • LinearMap.proj i ∘ₗ ι) y = (fun i => (g i : ℚ_[p])) ⬝ᵥ ι y := by
    rw [LinearMap.sum_apply]
    exact Fintype.sum_congr _ _ fun i => Rat.smul_def _ _
  refine ⟨Fintype.linearIndependent_iff.2 fun g hg => congrFun (hT g ?_), ?_⟩
  · have := dotProduct_eq_zero _ fun y => (h g y).symm.trans (by rw [← hsum, hg]; rfl)
    ext (i | i)
    exacts [(eq_zero_of_add_div_root (congrFun this i)).1, (eq_zero_of_add_div_root (congrFun this i)).2]
  simp only [Nil.coordSpan, Submodule.mem_span_range_iff_exists_fun]
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', hg'⟩ := T.surjective_of_injective ((injective_iff_map_eq_zero T).2 hT)
    (Sum.elim (fun i => ((2 - p ^ 4) * T g (.inl i) - 2 * T g (.inr i)) / p ^ 4)
      fun i => ((2 - p ^ 4) * T g (.inr i) - 2 * (1 - p ^ 4) * T g (.inl i)) / p ^ 4)
  refine ⟨g', LinearMap.ext fun y => ?_⟩
  rw [LinearMap.smul_apply, hsum, hsum, h, h, ← smul_dotProduct, hg']
  congr 1 with i
  have := root_ne_zero p
  have := one_sub_root_ne_zero p
  have := one_add_root_ne_zero p
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weilUnit]
  push_cast
  rw [← one_sub_root_mul]
  field_simp
  ring

def embedding (c : ℕ) (Q : Matrix n n ℤ) : (n ⊕ n → ℚ_[p]) →ₗ[ℚ_[p]] (n ⊕ n) ⊕ (n ⊕ n) → ℚ_[p] where
  toFun y := Sum.elim
    (Sum.elim ((c / 2 : ℚ_[p]) • y ∘ .inl) (((1 - root p) / (2 * c) / root p) • mix Q (y ∘ .inl)))
    (Sum.elim (((1 - root p) / (2 * c)) • y ∘ .inr) ((c / 2 / root p) • mix Q (y ∘ .inr)))
  map_add' y z := by simp only [Pi.add_comp, map_add, smul_add, Sum.elim_add_add]
  map_smul' a y := by ext ((i | i) | (i | i)) <;> simp [Pi.smul_comp, mix_smul, mul_left_comm]

theorem embedding_comp_inl (y : n ⊕ n → ℚ_[p]) : embedding c Q y ∘ .inl =
    Sum.elim ((c / 2 : ℚ_[p]) • y ∘ .inl) (((1 - root p) / (2 * c) / root p) • mix Q (y ∘ .inl)) := rfl

theorem embedding_comp_inr (y : n ⊕ n → ℚ_[p]) : embedding c Q y ∘ .inr =
    Sum.elim (((1 - root p) / (2 * c)) • y ∘ .inr) ((c / 2 / root p) • mix Q (y ∘ .inr)) := rfl

theorem dotProduct_eq_add {K : Type*} [Ring K] (y z : n ⊕ n → K) :
    y ⬝ᵥ z = y ∘ .inl ⬝ᵥ z ∘ .inl + y ∘ .inr ⬝ᵥ z ∘ .inr := Fintype.sum_sum_type _

theorem norm_one_sub_root_div (hc : ‖(c : ℚ_[p])‖ = ‖(2 : ℚ_[p])‖) : ‖(1 - root p) / (2 * c)‖ ≤ 1 := by
  rw [norm_div, norm_mul, hc, ← sq]
  exact div_le_one_of_le₀ (norm_one_sub_root_le p) (by positivity)

variable [DecidableEq n]

def period (c : ℕ) (Q : Matrix n n ℤ) (τ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  letI P : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    fromBlocks ((c : ℂ) • 1) (-((c : ℂ)⁻¹ • Qᵀ.map (↑))) 0 ((c : ℂ)⁻¹ • 1)
  Pᵀ * fromBlocks τ 0 0 τ * P

theorem continuous_period (c : ℕ) (Q : Matrix n n ℤ) : Continuous (period c Q) :=
  (continuous_const.matrix_mul (continuous_id.matrix_fromBlocks continuous_const continuous_const
    continuous_id)).matrix_mul continuous_const

theorem dotProduct_period {x : n ⊕ n → ℂ} {v w : n → ℂ}
    (hv : v = (c : ℂ) • x ∘ .inl - (c : ℂ)⁻¹ • mix Qᵀ (x ∘ .inr)) (hw : w = (c : ℂ)⁻¹ • x ∘ .inr) :
    x ⬝ᵥ period c Q τ *ᵥ x = v ⬝ᵥ τ *ᵥ v + w ⬝ᵥ τ *ᵥ w := by
  rw [period, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [fromBlocks_mulVec, smul_mulVec, neg_mulVec, one_mulVec, zero_mulVec, zero_add, add_zero,
    ← mix_eq_mulVec, ← sub_eq_add_neg, ← hv, ← hw, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]

variable [NeZero c]

theorem period_mem (hτ : τ ∈ upperHalfSpace n) : period c Q τ ∈ upperHalfSpace _ := by
  have hs : (period c Q τ).IsSymm := by
    rw [Matrix.IsSymm, period, transpose_mul, transpose_mul, transpose_transpose,
      (hτ.1.fromBlocks transpose_zero hτ.1).eq, Matrix.mul_assoc]
  have him {m : Type} [Fintype m] (τ : Matrix m m ℂ) (x : m → ℝ) :
      star x ⬝ᵥ τ.map Complex.im *ᵥ x = ((fun i => (x i : ℂ)) ⬝ᵥ τ *ᵥ fun i => (x i : ℂ)).im := by
    simp [dotProduct, mulVec]
  refine ⟨hs, .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simp [hs.apply i j]) fun x hx => ?_⟩
  let v : n → ℝ := (c : ℝ) • x ∘ .inl - (c : ℝ)⁻¹ • mix Qᵀ (x ∘ .inr)
  let w : n → ℝ := (c : ℝ)⁻¹ • x ∘ .inr
  rw [him, dotProduct_period (v := fun i => v i) (w := fun i => w i) (by ext; simp [v, mix_apply])
    (by ext; simp [w]), Complex.add_im, ← him, ← him]
  have h0 := hτ.2.posSemidef.dotProduct_mulVec_nonneg
  by_cases h : x ∘ .inr = 0
  · refine add_pos_of_pos_of_nonneg (hτ.2.dotProduct_mulVec_pos fun hv => hx ?_) (h0 _)
    rw [← Sum.elim_comp_inl_inr x, h, show x ∘ .inl = 0 by simpa [v, h, NeZero.ne c] using hv]
    exact Sum.elim_zero_zero
  · exact add_pos_of_nonneg_of_pos (h0 _) (hτ.2.dotProduct_mulVec_pos (by simp [w, h, NeZero.ne c]))

namespace IsTwist
variable (hQ : IsTwist p Q)
include hQ

theorem embedding_dotProduct (y z : n ⊕ n → ℚ_[p]) :
    embedding c Q y ∘ .inl ⬝ᵥ embedding c Q z ∘ .inr = 0 := by
  have := root_ne_zero p
  have : (c : ℚ_[p]) ≠ 0 := NeZero.ne _
  simp only [embedding_comp_inl, embedding_comp_inr, sumElim_dotProduct_sumElim, smul_dotProduct,
    dotProduct_smul, hQ.mix_dotProduct_mix, smul_eq_mul]
  field_simp
  ring

theorem independent_embedding : LinearIndependent ℚ (fun i => LinearMap.proj i ∘ₗ embedding (p := p) c Q) ∧
    ∀ ξ ∈ Nil.coordSpan (embedding (p := p) c Q), weilUnit p • ξ ∈ Nil.coordSpan (embedding c Q) := by
  let T (g : (n ⊕ n) ⊕ (n ⊕ n) → ℚ) : (n ⊕ n) ⊕ (n ⊕ n) → ℚ := Sum.elim
    (Sum.elim ((c / 2 : ℚ) • (g ∘ .inl) ∘ .inl - (2 * c : ℚ)⁻¹ • mix Qᵀ ((g ∘ .inl) ∘ .inr))
      ((2 * c : ℚ)⁻¹ • (g ∘ .inr) ∘ .inl))
    (Sum.elim ((2 * c : ℚ)⁻¹ • mix Qᵀ ((g ∘ .inl) ∘ .inr))
      (((p ^ 4 - 1) / (2 * c) : ℚ) • (g ∘ .inr) ∘ .inl + (c / 2 : ℚ) • mix Qᵀ ((g ∘ .inr) ∘ .inr)))
  obtain ⟨L, hL⟩ : ∃ L : _ →ₗ[ℚ] _, ∀ g, L g = T g := ⟨(AddMonoidHom.mk' T fun g h => by
    ext ((i | i) | (i | i)) <;> simp [T, Pi.add_comp] <;> ring).toRatLinearMap, fun _ => rfl⟩
  refine independent_and_smul_mem L (fun g hg => ?_) fun g y => ?_
  · have hmix (x : n → ℚ) : mix Qᵀ x = 0 ↔ x = 0 := ⟨fun h => by
      simpa [h, sub_eq_zero, one_lt_pow_four.ne'] using (hQ.transpose.mix_mix x).symm, fun h => by simp [h]⟩
    have hz {m : Type} (x : m ⊕ m → ℚ) : x = 0 ↔ x ∘ .inl = 0 ∧ x ∘ .inr = 0 := by simp [funext_iff]
    simp only [hL, hz, T, Sum.elim_comp_inl, Sum.elim_comp_inr] at hg ⊢
    obtain ⟨⟨h₁, h₃⟩, h₂, h₄⟩ := hg
    simp only [smul_eq_zero_iff_right (inv_ne_zero (NeZero.ne (2 * c : ℚ))), hmix] at h₂ h₃
    exact ⟨⟨by simpa [h₂, NeZero.ne c] using h₁, h₂⟩, h₃, by simpa [h₃, hmix, NeZero.ne c] using h₄⟩
  · have := root_ne_zero p
    have : (c : ℚ_[p]) ≠ 0 := NeZero.ne _
    have hcast (x : n → ℚ) (i) : ((mix Qᵀ x i : ℚ) : ℚ_[p]) = mix Qᵀ (fun j => (x j : ℚ_[p])) i :=
      map_mix (Rat.castHom _) ..
    simp only [dotProduct_eq_add, embedding_comp_inl, embedding_comp_inr, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_smul, dotProduct_mix]
    simp only [← smul_dotProduct, ← add_dotProduct]
    congr 2 <;> ext i <;>
      simp only [hL, T, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] <;> push_cast [hcast, ← one_sub_root_mul] <;> field_simp <;> ring

variable (hc : ‖(c : ℚ_[p])‖ = ‖(2 : ℚ_[p])‖)
include hc

theorem isHalf_embedding : IsHalf (weilUnit p) (embedding c Q) where
  norm_eq y := by
    have h (x : n → ℚ_[p]) := mul_le_of_le_one_left (norm_nonneg x) (norm_one_sub_root_div hc)
    simp only [norm_eq_max, embedding_comp_inl, embedding_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      norm_smul, hQ.norm_mix, norm_div _ (root p), norm_root, div_one,
      show ‖(c / 2 : ℚ_[p])‖ = 1 by simp [hc], one_mul, max_eq_left (h _), max_eq_right (h _)]
  pairing_eq y z := by
    rw [pairing_eq_dotProduct, hQ.embedding_dotProduct, dotProduct_comm, hQ.embedding_dotProduct, sub_self]
  even y _ := by simp [splitForm_eq_dotProduct, hQ.embedding_dotProduct]
  independent := hQ.independent_embedding.1
  smul_mem := hQ.independent_embedding.2

theorem thetaTest_embedding (y m : n ⊕ n → ℚ_[p]) : thetaTest (embedding c Q y) m = halfTest y
    (components Q ((c : ℚ_[p]) • m ∘ .inl - (c : ℚ_[p])⁻¹ • mix Qᵀ (m ∘ .inr), (c : ℚ_[p])⁻¹ • m ∘ .inr)) := by
  have := root_ne_zero p
  have : (c : ℚ_[p]) ≠ 0 := NeZero.ne _
  refine if_congr ?_ (congrArg _ ?_) rfl
  · rw [norm_eq_max, max_le_iff, ← hQ.transpose.norm_mix (_ ∘ Sum.inr)]
    simp only [embedding_comp_inr, Pi.add_comp, Sum.elim_comp_inl, Sum.elim_comp_inr, map_add, mix_smul,
      hQ.mix_mix_padic, components_apply]
    have hγ := norm_one_sub_root_div hc
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨integral_combination (c / 2) ((1 - root p) / (2 * c) / root p) h₁ h₂
        (by simp [hc]) (by simpa [norm_root] using hγ) ?_,
      integral_combination c (-((1 + root p) / c / root p)) h₁ h₂ (integral_natCast c)
        (by simp [hc, norm_root, norm_one_add_root]) ?_⟩,
      fun ⟨h₁, h₂⟩ => ⟨integral_combination ((1 + root p) / c) _ h₁ h₂
        (by simp [hc, norm_one_add_root]) hγ ?_,
      integral_combination (c * root p) (-(c / 2 * root p)) h₁ h₂
        (integral_mul (integral_natCast c) (norm_root p).le) (by simp [hc, norm_root]) ?_⟩⟩ <;>
      match_scalars <;> field_simp <;> ring
  · rw [splitForm_eq_dotProduct, hQ.embedding_dotProduct]
    simp only [dotProduct_eq_add, embedding_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_smul,
      dotProduct_mix, components_apply, mix_smul, smul_dotProduct, add_dotProduct, sub_dotProduct, smul_eq_mul]
    field_simp
    ring

theorem onGraph_theta (hinv : (c : ℚ)⁻¹ ∈ awayInt p) (hτ : τ ∈ upperHalfSpace n) (y : n ⊕ n → ℚ_[p]) :
    onGraph Q (theta τ) y =
      (modulus (2 : ℚ_[p]) : ℂ) ^ Fintype.card n * theta (period c Q τ) (embedding c Q y) := by
  obtain ⟨t, ht⟩ : ∃ t : awayInt p, (t : ℚ) = (c : ℚ)⁻¹ := ⟨⟨_, hinv⟩, rfl⟩
  let u : (awayInt p)ˣ := .mkOfMulEqOne c t (Subtype.ext (by simp [ht]))
  let σ : (n ⊕ n → awayInt p) ≃ (n → awayInt p) × (n → awayInt p) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <| (Equiv.prodComm _ _).trans <|
      ((MulAction.toPerm u⁻¹).prodShear fun w : n → awayInt p =>
        (MulAction.toPerm u).trans (.subRight (t • mix Qᵀ w))).trans (.prodComm _ _)
  have hσ (m) : σ m = ((c : awayInt p) • m ∘ .inl - t • mix Qᵀ (m ∘ .inr), t • m ∘ .inr) := rfl
  have h₁ (K : Type) [Field K] [CharZero K] (m) :
      castVec K (σ m).1 = (c : K) • castVec K m ∘ .inl - (c : K)⁻¹ • mix Qᵀ (castVec K m ∘ .inr) := by
    ext
    simp [hσ, castVec, mix_apply, ht]
  have h₂ (K : Type) [Field K] [CharZero K] (m) : castVec K (σ m).2 = (c : K)⁻¹ • castVec K m ∘ .inr := by
    ext
    simp [hσ, castVec, ht]
  rw [← inv_mul_eq_iff_eq_mul₀ (NeZero.ne _)]
  refine (σ.hasSum_iff.2 (hQ.hasSum_onGraph hτ y)).unique
    ((hasSum_thetaTest (period_mem hτ) _).congr_fun fun m => ?_)
  rw [hQ.thetaTest_embedding hc, weight_eq, dotProduct_period (h₁ ℂ m) (h₂ ℂ m), add_div, e_add, ← h₁, ← h₂]
  rfl

end IsTwist

end MainClauses.AnabelianReciprocity.Forms.Theta.Half
