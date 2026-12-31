import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.ComponentMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem eq_of_pow_eq_one_of_norm_sub_lt_one₃ {F : Type} [NormedField F] [IsUltrametricDist F] {k : ℕ} (hk : ‖(k : F)‖ = 1) {η ζ : F}
    (hη : η ^ k = 1) (hζ : ζ ^ k = 1) (h : ‖η - ζ‖ < 1) : η = ζ := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hζn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0).1 this
  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζn; exact zero_ne_one hζn
  set x := η * ζ⁻¹ with hxdef
  have hx : x ^ k = 1 := by rw [hxdef, mul_pow, inv_pow, hη, hζ, inv_one, mul_one]
  have hxn : ‖x‖ = 1 := by
    have := congrArg norm hx; rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk0).1 this
  have hx1 : ‖x - 1‖ < 1 := by
    have : x - 1 = (η - ζ) * ζ⁻¹ := by rw [hxdef, sub_mul, mul_inv_cancel₀ hζ0]
    rw [this, norm_mul, norm_inv, hζn, inv_one, mul_one]; exact h
  have hle : ∀ n, ‖∑ i ∈ Finset.range n, x ^ i‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_pow, hxn, one_pow]))
  have hsm : ∀ i, ‖x ^ i - 1‖ < 1 := by
    intro i
    rw [← mul_geom_sum, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hle i)).trans_lt hx1
  have hlt : ∀ n, ‖∑ i ∈ Finset.range n, (x ^ i - 1)‖ < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (hsm n))
  by_contra hne
  have hxne : x ≠ 1 := by
    intro h1; apply hne
    have : η = x * ζ := by rw [hxdef, mul_assoc, inv_mul_cancel₀ hζ0, mul_one]
    rw [this, h1, one_mul]
  have hsum0 : ∑ i ∈ Finset.range k, x ^ i = 0 := by
    have := mul_geom_sum x k
    rw [hx, sub_self, mul_eq_zero] at this
    exact this.resolve_left (sub_ne_zero.2 hxne)
  have hS : ∑ i ∈ Finset.range k, (x ^ i - 1) = -(k : F) := by
    rw [Finset.sum_sub_distrib, hsum0]; simp
  have h3 := hlt k
  rw [hS, norm_neg, hk] at h3
  exact lt_irrefl _ h3

theorem apply_rootOfUnity_eq_of_component_eq {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData K E)
    (τ τ' : SgK K E) (hjj : X.j τ = X.j τ') (ζ : K) (k : ℕ) (hk : 0 < k) (hpk : ¬ p ∣ k)
    (hζ : ζ ^ k = 1) : τ ζ = τ' ζ := by
  obtain ⟨σ, hσ⟩ := lies_ex τ
  obtain ⟨σ', hσ'⟩ := lies_ex τ'
  rw [j_eq_K X σ τ hσ, j_eq_K X σ' τ' hσ'] at hjj
  have hn : ∀ t : SgK K E, ‖((t ζ : E) : Qp p)‖ ≤ 1 := fun t => by
    have h1 : ((t ζ : E) : Qp p) ^ k = 1 := by
      rw [← IntermediateField.coe_pow, ← map_pow, hζ, map_one]; rfl
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 this).le
  let a : OE E := ⟨((τ ζ : E) : Qp p), (τ ζ).2, hn τ⟩
  let a' : OE E := ⟨((τ' ζ : E) : Qp p), (τ' ζ).2, hn τ'⟩
  have e1 : thS σ (algebraMap _ (IntegersTensorAinf E) a) = (((ζ : Qp p)) : ℂ_[p]) := by
    rw [thetaEmbedding_algebraMap]; exact congrArg (fun y : Qp p => (y : ℂ_[p])) (hσ ζ)
  have e2 : thS σ' (algebraMap _ (IntegersTensorAinf E) a') = (((ζ : Qp p)) : ℂ_[p]) := by
    rw [thetaEmbedding_algebraMap]; exact congrArg (fun y : Qp p => (y : ℂ_[p])) (hσ' ζ)
  have e3 : jS σ' (a - a') = 0 := by
    rw [map_sub, sub_eq_zero]
    have h0 : jS σ a = jS σ' a' := by
      show residueDatum (thO σ (algebraMap _ _ a)) = residueDatum (thO σ' (algebraMap _ _ a'))
      exact congrArg residueDatum (Subtype.ext (e1.trans e2.symm))
    rw [← h0, hjj]
  have e4 : ‖thS σ' (algebraMap _ (IntegersTensorAinf E) (a - a'))‖ < 1 := residue_eq_zero_iff_norm_lt_one₂.1 e3
  rw [map_sub, map_sub, e2] at e4
  have e5 : thS σ' (algebraMap _ (IntegersTensorAinf E) a) = ((σ' (τ ζ) : Qp p) : ℂ_[p]) := thetaEmbedding_algebraMap σ' a
  rw [e5, ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends] at e4
  have hk1 : ‖(k : Qp p)‖ = 1 := WeilDeligneTheory.norm_nat_one hpk
  have hη : (σ' (τ ζ) : Qp p) ^ k = 1 := by rw [← map_pow, ← map_pow, hζ, map_one, map_one]
  have hζ' : ((ζ : Qp p)) ^ k = 1 := by rw [← IntermediateField.coe_pow, hζ]; rfl
  have := eq_of_pow_eq_one_of_norm_sub_lt_one₃ hk1 hη hζ' e4
  exact (RingHom.injective σ'.toRingHom) (this.trans (hσ' ζ).symm)
end ArtinAllFieldsProofs.EmbeddingComponentSubfield
