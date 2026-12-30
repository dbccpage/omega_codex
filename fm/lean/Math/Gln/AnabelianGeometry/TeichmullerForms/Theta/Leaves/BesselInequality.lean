import Gln.AnabelianGeometry.TeichmullerForms.Theta.Leaves.Weyl

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Holomorphic Siegel Siegel.Theta
open scoped BoundedContinuousFunction InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem card_mul_sq_le {I : Type} [Fintype I] {v : I → H} {x y : H} (hv : ∀ i, ‖v i‖ = ‖x‖)
    (ho : ∀ i j, ⟪v i, v j⟫_ℂ ≠ 0 → i = j) (hy : ∀ i, ‖⟪v i, y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    Fintype.card I * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have : Orthonormal ℂ fun i => (‖x‖⁻¹ : ℂ) • v i :=
    ⟨by simp [norm_smul, hv, hx], fun i j h => by simp [inner_smul_left, inner_smul_right, not_imp_comm.1 (ho i j) h]⟩
  grw [mul_pow, ← this.sum_inner_products_le (s := .univ) y]
  simp [inner_smul_left, hy, field]

theorem eq_zero_of_almost_orthogonal {L : Type} {x : L → H} (h : HasSum x 0)
    (ho : ∀ M, (∀ l, ‖x l‖ ≤ M) → ∀ l (s : Finset L), l ∉ s → ∑ k ∈ s, ‖⟪x l, x k⟫_ℂ‖ ≤ ‖x l‖ * M * 2⁻¹) (l : L) :
    x l = 0 := by
  classical
  have hM := le_ciSup h.summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  have : Nonempty L := ⟨l⟩
  have : ⨆ l, ‖x l‖ ≤ (⨆ l, ‖x l‖) / 2 := ciSup_le fun l => by
    have : ‖⟪x l, 0⟫_ℂ - ⟪x l, x l⟫_ℂ‖ ≤ ‖x l‖ * (⨆ l, ‖x l‖) * 2⁻¹ := by
      refine le_of_tendsto (Tendsto.sub_const (h.mapL (innerSL ℂ (x l))) _).norm ?_
      filter_upwards [eventually_ge_atTop {l}] with s hs
      simp only [innerSL_apply_apply]
      rw [← Finset.sum_erase_eq_sub (hs (Finset.mem_singleton_self l))]
      exact (norm_sum_le _ _).trans (ho _ hM l _ (s.notMem_erase l))
    simp only [inner_zero_right, zero_sub, norm_neg, ← inner_self_re_eq_norm, inner_self_eq_norm_sq] at this
    nlinarith [hM l, norm_nonneg (x l)]
  exact norm_le_zero_iff.1 (by linarith [hM l])

variable {d : Type} [Fintype d] [DecidableEq d] {n : ℕ} {β γ : Matrix.symplecticGroup d ℚ}

variable (d n) in
abbrev Copies : Type := d × Fin n ⊕ d × Fin n → ℝ

theorem InLeaf.out {f : Copies d n → ℂ} (h : InLeaf (diagonalHom _ β) f) : InLeaf (diagonalHom _ (β : Leaf d).out) f :=
  h.of_mem_thetaGroup (by simpa using diagonalHom_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' (β : Leaf d)).symm))

theorem InLeaf.of_out {f : Copies d n → ℂ} (h : InLeaf (diagonalHom _ (β : Leaf d).out) f) : InLeaf (diagonalHom _ β) f :=
  h.of_mem_thetaGroup (by simpa using diagonalHom_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' (β : Leaf d))))

theorem InLeaf.isEigen_glue {f : Copies d n → ℂ} (h : InLeaf (diagonalHom _ β) f) (t : Fin n → ℤ) (v : d ⊕ d → ℤ) :
    IsEigen (glue fun i => (t i : ℝ) • ratAct β (Int.cast ∘ v)) ((∑ i, t i ^ 2 * splitForm v : ℤ) / 2) f := by
  have e (i) : (Int.cast ∘ (t i • v) : d ⊕ d → ℝ) = (t i : ℝ) • Int.cast ∘ v := by ext; simp
  simpa only [comp_glue, ratAct_glue, splitForm_glue, splitForm_smul, e, map_smul] using h (glue fun i => t i • v)

theorem InLeaf.isEigen_single {f : Copies d n → ℂ} (h : InLeaf (diagonalHom _ β) f) (j : Fin n) (v : d ⊕ d → ℤ) :
    IsEigen (glue (Pi.single j (ratAct β (Int.cast ∘ v)))) ((splitForm v : ℤ) / 2) f := by
  convert h.isEigen_glue (Pi.single j 1) v <;> simp [Pi.single_apply]

omit [DecidableEq d] in
theorem pairing_glue_single (a : Fin n → d ⊕ d → ℝ) (j : Fin n) (b : d ⊕ d → ℝ) :
    pairing (glue a) (glue (Pi.single j b)) = pairing (a j) b := by
  simp [pairing_glue, Pi.single_apply, apply_ite]

theorem ratAct_single (β : Matrix.symplecticGroup d ℚ) (k l : d ⊕ d) :
    ratAct β (Int.cast ∘ (Pi.single l 1 : d ⊕ d → ℤ)) k = (β.1 k l : ℝ) := by
  simp [ratAct_apply, Pi.single_apply]

variable (d) in
def threshold : ℕ := Fintype.card ((d ⊕ d) × (d ⊕ d)) * exponent d * 2

section unitary
variable {T : (Copies d (n + 1) →ᵇ ℂ) →L[ℂ] H} (hT : ∀ a : Fin (n + 1) → d ⊕ d → ℝ, a 0 = 0 → IsUnitary (glue a) T)
include hT

section pair
variable {f g : Copies d (n + 1) →ᵇ ℂ} (hf : InLeaf (diagonalHom _ β) f) (hg : InLeaf (diagonalHom _ γ) g)
include hf hg

theorem den_pow_mul_le (k l : d ⊕ d) :
    (((β⁻¹ * γ).1 k l).den : ℝ) ^ n * ‖⟪T f, T g⟫_ℂ‖ ^ 2 ≤ (‖T f‖ * ‖T g‖) ^ 2 := by
  obtain ⟨v, hv⟩ := exists_pairing_eq_apply ℝ k
  generalize hq : (β⁻¹ * γ).1 k l = q
  let a (t : Fin n → Fin q.den) : Copies d (n + 1) := glue fun i =>
    (Matrix.vecCons (0 : ℤ) (t ·) i : ℤ).cast (R := ℝ) • ratAct γ (Int.cast ∘ (Pi.single l 1 : d ⊕ d → ℤ))
  have ha (t) : IsUnitary (a t) T := hT _ (by simp)
  refine .trans (by simp) (card_mul_sq_le (v := fun t => T (weylOp (a t) f)) (fun t => ha t f)
    (fun t t' h => funext fun j => ?_) fun t => ?_)
  · obtain ⟨z, hz⟩ := (hT _ (by simp)).exists_int ((hf.isEigen_single j.succ v).weylOp (a t))
      ((hf.isEigen_single j.succ v).weylOp (a t')) h
    simp only [a, pairing_glue_single, pairing_smul, add_sub_add_right_eq_sub, ← sub_mul, Matrix.cons_val_succ] at hz
    rw [pairing_ratAct_right, hv, ratAct_ratAct, ratAct_single, hq] at hz
    have hz : (((t' j : ℕ) - (t j : ℕ) : ℤ) : ℚ) * q = z := by exact_mod_cast hz
    have : (q.den : ℤ) ∣ (t' j : ℕ) - (t j : ℕ) := q.isCoprime_num_den.symm.dvd_of_dvd_mul_right
      ⟨z, Int.cast_injective (α := ℚ) (by simp only [Int.cast_mul, ← hz, ← q.mul_den_eq_num]; push_cast; ring)⟩
    exact Fin.ext ((Nat.modEq_of_dvd this).eq_of_lt_of_lt (t j).2 (t' j).2)
  · rw [← (ha t).inner_eq f g, isEigen_iff.1 (hg.isEigen_glue _ _), map_smul, inner_smul_right, norm_mul,
      norm_e_ofReal, one_mul]

theorem norm_inner_le_denominator [Nonempty d] (hn : threshold d ≤ n) :
    ‖⟪T f, T g⟫_ℂ‖ ≤ ‖T f‖ * ‖T g‖ * ((denominator (β⁻¹ * γ) : ℝ) ^ exponent d)⁻¹ := by
  obtain ⟨k, hk⟩ := Finite.exists_max fun k : (d ⊕ d) × (d ⊕ d) => ((β⁻¹ * γ).1 k.1 k.2).den
  have := denominator_pos (β⁻¹ * γ)
  rw [le_mul_inv_iff₀' (by positivity), ← sq_le_sq₀ (by positivity) (by positivity), mul_pow]
  refine .trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (den_pow_mul_le hT hf hg k.1 k.2)
  simp only [← Nat.cast_pow, Nat.cast_le]
  refine .trans ?_ (Nat.pow_le_pow_right (Rat.den_pos _) hn)
  rw [threshold, pow_mul, pow_mul]
  gcongr
  exact Finset.prod_le_pow_card _ _ _ fun k _ => hk k

theorem leaf_eq_of_denominator (j : Fin n) (h : ⟪T f, T g⟫_ℂ ≠ 0) (h1 : denominator (β⁻¹ * γ) = 1) :
    (β : Leaf d) = γ := by
  obtain ⟨u, hu⟩ := (hasDenominator (β⁻¹ * γ)).exists_eq
  rw [h1, Nat.cast_one, one_smul] at hu
  refine QuotientGroup.eq.2 (mem_thetaGroup hu fun v => ?_)
  have := hf.isEigen_single j.succ (u.mulVec v)
  rw [← ratAct_intCast hu, ratAct_ratAct, mul_inv_cancel_left] at this
  obtain ⟨z, hz⟩ := (hT _ (by simp)).exists_int this (hg.isEigen_single j.succ v) h
  exact ⟨-z, Int.cast_injective (α := ℝ) (by push_cast; linarith)⟩

end pair

theorem map_eq_zero_of_hasSum [Nonempty d] (hn : threshold d < n) {f : Leaf d → Copies d (n + 1) →ᵇ ℂ}
    (hf : ∀ l, InLeaf (diagonalHom _ l.out) (f l)) {F} (h : HasSum f F) (hF : T F = 0) : ∀ l, T (f l) = 0 := by
  refine eq_zero_of_almost_orthogonal (hF ▸ h.mapL T) fun M hM l s hl => ?_
  have := (norm_nonneg _).trans (hM l)
  rw [← Finset.sum_filter_of_ne (p := fun k : Leaf d => 1 < denominator (l.out⁻¹ * k.out))]
  · grw [← sum_inv_denominator_le l.out⁻¹ fun k hk => (Finset.mem_filter (s := s).1 hk).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    grw [norm_inner_le_denominator hT (hf l) (hf k) hn.le, hM k]
  · refine fun k hk h0 => lt_of_le_of_ne (denominator_pos _) fun h1 => hl ?_
    have := leaf_eq_of_denominator hT (hf l) (hf k) ⟨_, hn⟩ (norm_ne_zero_iff.1 h0) h1.symm
    simp only [QuotientGroup.out_eq'] at this
    rwa [this]

end unitary

variable [Nonempty d] (hn : threshold d < n) {f : Leaf d → Copies d (n + 1) →ᵇ ℂ} {F : Copies d (n + 1) →ᵇ ℂ}
  (hf : ∀ l, InLeaf (diagonalHom _ l.out) (f l)) (h : HasSum f F)
include hn hf h

theorem finite_support_of_hasLevel {N : ℕ} (hN : 0 < N) (hF : HasLevel N F) : f.support.Finite := by
  refine (finite_hasDenominator hN).subset fun l hl i j => ?_
  obtain ⟨v, hv⟩ := exists_pairing_eq_apply ℝ i
  let a : Copies d (n + 1) := glue (Pi.single 0 ((N : ℝ) • Int.cast ∘ v))
  have ha : weylOp a F = F := DFunLike.coe_injective <| by
    rw [coe_weylOp]
    convert hF (glue (Pi.single 0 v)) with k
    obtain k | k := k <;> simp [a, glue, Pi.single_apply, ite_apply]
  have := map_eq_zero_of_hasSum (T := toHilbert ∘L (weylOp a - 1)) (fun b hb g => by
    simpa [weylOp_comm (glue b) a, a, pairing_glue_single, hb] using isUnitary_toHilbert (glue b) (weylOp a g - g))
    hn hf h (by simp [ha]) l
  have e : toHilbert (weylOp a (f l)) = toHilbert (f l) := by simpa [sub_eq_zero] using this
  have he := (hf l).isEigen_single 0 (Pi.single j 1)
  obtain ⟨z, hz⟩ := (isUnitary_toHilbert _).exists_int (he.weylOp a) he
    (by rw [e]; exact inner_self_ne_zero.2 (mt (hf l).eq_zero hl))
  rw [pairing_glue_single, Pi.single_eq_same, pairing_smul, pairing_swap, hv, ratAct_single] at hz
  exact ⟨z, Rat.cast_injective (α := ℝ) (by push_cast; linarith)⟩

theorem exists_eq_mul_realTheta {τ} (hτ : τ ∈ upperHalfSpace _) {G : Copies d (n + 1) → ℂ} (hG : G ∈ thetaSpan τ)
    (hF : F = G ∘ ratAct (diagonalHom _ β)⁻¹) : ∃ c, ∀ x, f β x = c * realTheta τ (ratAct (diagonalHom _ β)⁻¹ x) := by
  obtain ⟨θ, hθ, e⟩ := exists_coe_eq_realTheta (diagonalHom _ β) hτ
  obtain ⟨T, hT, h0, hc⟩ := InLeaf.exists_quotient hθ
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hG
  have hF : F = ∑ a ∈ b.support, b a • weylOp (ratAct (diagonalHom _ β) fun i => a i) θ := by
    ext x
    simp [hF, coe_weylOp, e, weylReal_ratAct, Finsupp.sum]
  have h0 (a) : T (weylOp a θ) = 0 := by rw [← norm_eq_zero, hT, h0, norm_zero]
  obtain ⟨c, hc⟩ := hc _ (hf β).of_out (map_eq_zero_of_hasSum (fun _ _ => hT _) hn hf h (by simp [hF, h0]) β)
  exact ⟨c, by simp [hc, e]⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
