import Gln.AnabelianGeometry.TeichmullerForms.Prym.AbelMaps
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Projector

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity RiemannSurface Siegel Matrix Complex Polarisations AbelMaps
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} [Fintype ι] [Fintype ι']

def HasMultiplier (c : ℕ) (γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) : Prop :=
  ∀ y z, pairing (γ *ᵥ y) (γ *ᵥ z) = c * pairing y z

variable {c c' : ℕ} {γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} {τ τ' : Matrix ι ι ℂ}

namespace IsogenyBounds
open scoped ComplexOrder
variable {A B C D M : Matrix ι ι ℂ}

theorem posDef_imPart_iff (hτ : τ.IsSymm) : (imPart τ).PosDef ↔ τ ∈ upperHalfSpace ι := by
  have real (z : ι → ℂ) : star z ⬝ᵥ imPart τ *ᵥ z =
      (re ∘ z ⬝ᵥ τ.map im *ᵥ re ∘ z + im ∘ z ⬝ᵥ τ.map im *ᵥ im ∘ z : ℝ) := by
    refine Complex.ext (by simp [imPart, dotProduct, mulVec, Finset.sum_add_distrib])
      ((im_star_dotProduct (τ.map im) z z).trans ?_)
    rw [ofReal_im, dotProduct_comm, mulVec_dotProduct_of_isSymm (hτ.map _), sub_self]
  simp only [posDef_iff_dotProduct_mulVec, real, zero_lt_real]
  refine ⟨fun h => ⟨hτ, .of_dotProduct_mulVec_pos (hτ.map im) fun y hy => ?_⟩,
    fun h => ⟨by ext i j; simp [imPart, hτ.apply i j], fun z hz => ?_⟩⟩
  · simpa [Function.comp_def] using h.2 (x := ofReal ∘ y) (by simpa [funext_iff] using hy)
  have nonneg := h.2.posSemidef.dotProduct_mulVec_nonneg
  obtain hz | hz : re ∘ z ≠ 0 ∨ im ∘ z ≠ 0 :=
    not_and_or.1 fun h => hz (funext fun i => Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  exacts [add_pos_of_pos_of_nonneg (h.2.dotProduct_mulVec_pos hz) (nonneg _),
    add_pos_of_nonneg_of_pos (nonneg _) (h.2.dotProduct_mulVec_pos hz)]

omit [Fintype ι] in
theorem sub_conjTranspose (hτ : τ.IsSymm) : τ - τᴴ = (2 * I) • imPart τ := by
  ext i j
  simp [imPart, hτ.apply i j, sub_conj, mul_right_comm]

theorem exists_intMatrix (h : ∀ y, M *ᵥ periodVector τ y ∈ (periodVector τ').range) :
    ∃ γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, ∀ y, periodVector τ' (γ *ᵥ y) = M *ᵥ periodVector τ y := by
  classical
  choose a ha using fun i => h (Pi.single i 1)
  have : (periodVector τ').comp (of a)ᵀ.mulVecLin.toAddMonoidHom =
      M.mulVecLin.toAddMonoidHom.comp (periodVector τ) := by
    ext i : 2
    exact (congrArg (periodVector τ') (mulVec_single_one (of a)ᵀ i)).trans (ha i)
  exact ⟨_, DFunLike.congr_fun this⟩

variable [DecidableEq ι]

theorem periodVector_eq_mulVec (τ : Matrix ι ι ℂ) (y : ι ⊕ ι → ℤ) :
    periodVector τ y = fromCols 1 (-τ) *ᵥ fun i => (y i : ℂ) := by
  simp [periodVector, fromCols_mulVec, Function.comp_def, neg_mulVec, sub_eq_add_neg]

theorem periodVector_mulVec_iff (h : γ.map Int.cast = fromBlocks A B C D) :
    (∀ y, periodVector τ' (γ *ᵥ y) = M *ᵥ periodVector τ y) ↔ A - τ' * C = M ∧ B - τ' * D = -(M * τ) := by
  have cast (y) : (fun i => ((γ *ᵥ y) i : ℂ)) = fromBlocks A B C D *ᵥ fun i => (y i : ℂ) := by
    ext
    simp [← h, mulVec, dotProduct]
  simp only [periodVector_eq_mulVec, cast, mulVec_mulVec, fromCols_mul_fromBlocks, mul_fromCols, one_mul,
    mul_one, neg_mul, mul_neg, ← sub_eq_add_neg, ← fromCols_ext_iff]
  refine ⟨fun h => ext_of_mulVec_single fun i => ?_, fun h _ => by rw [h]⟩
  convert h (Pi.single i 1) <;> simp [Pi.single_apply]

theorem block_relations (hγ : HasMultiplier c γ) (h : γ.map Int.cast = fromBlocks A B C D) (σ : Matrix ι ι ℂ) :
    (C * σ + D)ᵀ * A - (A * σ + B)ᵀ * C = (c : ℂ) • 1 ∧
      (C * σ + D)ᵀ * B - (A * σ + B)ᵀ * D = -((c : ℂ) • σᵀ) := by
  have entry (k l) := congrArg (Int.cast : ℤ → ℂ) (hγ (Pi.single k 1) (Pi.single l 1))
  have cast (k l) : (γ k l : ℂ) = fromBlocks A B C D k l := congrFun₂ h k l
  simp only [mulVec_single_one, pairing] at entry
  have h₁ : Aᵀ * C - Cᵀ * A = 0 := by ext k l; simpa [cast, mul_apply] using entry (.inl k) (.inl l)
  have h₂ : Bᵀ * D - Dᵀ * B = 0 := by ext k l; simpa [cast, mul_apply] using entry (.inr k) (.inr l)
  have h₃ : Aᵀ * D - Cᵀ * B = (c : ℂ) • 1 := by
    ext k l
    simpa [cast, mul_apply, Pi.single_apply, one_apply, @eq_comm _ l] using entry (.inl k) (.inr l)
  have h₄ : Dᵀ * A - Bᵀ * C = (c : ℂ) • 1 := by simpa using congrArg transpose h₃
  simp only [transpose_add, transpose_mul]
  exact ⟨by linear_combination (norm := noncomm_ring) h₄ - σᵀ * h₁,
    by linear_combination (norm := noncomm_ring) -h₂ - σᵀ * h₃⟩

theorem moebius_spec (hγ : HasMultiplier c γ) (hc : 0 < c) (hτ : τ ∈ upperHalfSpace ι) :
    IsUnit (denom γ τ).det ∧ moebius γ τ ∈ upperHalfSpace ι ∧
      (∀ y, periodVector (moebius γ τ) (γ *ᵥ y) = ((c : ℂ) • (denom γ τ)⁻¹ᵀ) *ᵥ periodVector τ y) ∧
      imPart (moebius γ τ) = (c : ℂ) • ((denom γ τ)⁻¹ᵀ * imPart τ * (denom γ τ)⁻¹ᵀᴴ) := by
  obtain ⟨A, B, C, D, h⟩ : ∃ A B C D : Matrix ι ι ℂ, γ.map Int.cast = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  obtain ⟨hA, hB⟩ := block_relations hγ h τ
  rw [hτ.1.eq] at hB
  have pair (σ) : (C * τ + D)ᵀ * (A * σ + B) - (A * τ + B)ᵀ * (C * σ + D) = (c : ℂ) • (σ - τ) := by
    rw [smul_sub]
    linear_combination (norm := noncomm_ring) hA * σ + hB
  have real : (fromBlocks A B C D)ᵀᴴ = fromBlocks A B C D := by ext : 1; simp [← h]
  simp only [fromBlocks_transpose, fromBlocks_conjTranspose, fromBlocks_inj] at real
  have bar {A B : Matrix ι ι ℂ} (hA : Aᵀᴴ = A) (hB : Bᵀᴴ = B) : A * τᴴ + B = (A * τ + B)ᵀᴴ := by
    simp only [transpose_add, transpose_mul, conjTranspose_add, conjTranspose_mul, hA, hB, hτ.1.eq]
  have first := pair τ
  have second := congr(-$(pair τᴴ))
  rw [sub_self, smul_zero, sub_eq_zero] at first
  rw [bar real.1 real.2.1, bar real.2.2.1 real.2.2.2, ← smul_neg, neg_sub, neg_sub,
    sub_conjTranspose hτ.1] at second
  simp only [periodVector_mulVec_iff h, moebius, denom, h, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  generalize A * τ + B = P, C * τ + D = Q at hA hB first second ⊢
  have pos := (posDef_imPart_iff hτ.1).2 hτ
  have unit : IsUnit Q.det := Ne.isUnit fun zero => by
    obtain ⟨v, ne, hv⟩ := exists_vecMul_eq_zero_iff.2 ((det_transpose Q).trans zero)
    have := congr(v ⬝ᵥ $second *ᵥ star v)
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← star_vecMul, ← mulVec_mulVec,
      dotProduct_mulVec v Qᵀ, hv] at this
    exact (pos.dotProduct_mulVec_pos (star_ne_zero.2 ne)).ne' (by simpa [smul_mulVec, hc.ne'] using this)
  have inv : Q⁻¹ᵀ * Qᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ unit, transpose_one]
  have eq : Q⁻¹ᵀ * Pᵀ = P * Q⁻¹ := by
    simpa [← mul_assoc, inv, mul_nonsing_inv_cancel_right _ _ unit] using congr(Q⁻¹ᵀ * $first.symm * Q⁻¹)
  have symm : (P * Q⁻¹).IsSymm := (transpose_mul _ _).trans eq
  have im : imPart (P * Q⁻¹) = (c : ℂ) • (Q⁻¹ᵀ * imPart τ * Q⁻¹ᵀᴴ) := by
    rw [← smul_right_inj (show 2 * I ≠ 0 by simp), ← sub_conjTranspose symm, smul_comm]
    have := congr(Q⁻¹ᵀ * $second * Q⁻¹ᵀᴴ)
    rwa [mul_sub, ← mul_assoc, ← mul_assoc, inv, one_mul, sub_mul, mul_assoc, ← conjTranspose_mul,
      ← conjTranspose_mul, inv, eq, conjTranspose_one, mul_one, Matrix.mul_smul, Matrix.mul_smul,
      smul_mul, smul_mul] at this
  refine ⟨unit, (posDef_imPart_iff symm).1 ?_, ⟨?_, ?_⟩, im⟩
  · rw [im]
    exact (pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (.of_mul_eq_one _ inv))).smul
      (Nat.cast_pos'.2 hc)
  · simpa [mul_sub, ← mul_assoc, inv, eq] using congr(Q⁻¹ᵀ * $hA)
  · simpa [mul_sub, ← mul_assoc, inv, eq] using congr(Q⁻¹ᵀ * $hB)

theorem eq_moebius (hc : 0 < c) (hτ : τ ∈ upperHalfSpace ι) (hτ' : τ' ∈ upperHalfSpace ι)
    (hM : M * imPart τ * Mᴴ = (c : ℂ) • imPart τ')
    (h : ∀ y, periodVector τ' (γ *ᵥ y) = M *ᵥ periodVector τ y) : HasMultiplier c γ ∧ τ' = moebius γ τ := by
  have ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have inv : (imPart τ)⁻¹ = Mᴴ * ((c : ℂ)⁻¹ • (imPart τ')⁻¹ * M) := inv_eq_right_inv <| by
    rw [← mul_assoc, mul_eq_one_comm, mul_assoc, ← mul_assoc M, hM]
    simp [ne, nonsing_inv_mul _ (isUnit_det_imPart hτ')]
  have form (z w) : riemannForm τ' (M *ᵥ z) (M *ᵥ w) = c * riemannForm τ z w := by
    simp [riemannForm, inv, star_mulVec, ← dotProduct_mulVec, smul_mulVec, ne]
  have hγ : HasMultiplier c γ := fun y z => Int.cast_injective (α := ℝ) <| by
    rw [← im_riemannForm_periodVector hτ', h, h, form]
    simp [im_riemannForm_periodVector hτ]
  obtain ⟨hA, hB⟩ := (periodVector_mulVec_iff (fromBlocks_toBlocks _).symm).1 h
  refine ⟨hγ, (mul_nonsing_inv_cancel_right _ τ' (moebius_spec hγ hc hτ).1).symm.trans
    (congrArg (· * (denom γ τ)⁻¹) ?_)⟩
  rw [denom]
  linear_combination (norm := noncomm_ring) -(hA * τ) - hB

theorem realPeriod_complexStructure (hτ : τ ∈ upperHalfSpace ι) (y : ι ⊕ ι → ℝ) :
    realPeriod τ (complexStructure τ *ᵥ y) = -I • realPeriod τ y := by
  have unit := hτ.2.det_pos.ne'.isUnit
  have : re ∘ realPeriod τ (complexStructure τ *ᵥ y) = im ∘ realPeriod τ y ∧
      im ∘ realPeriod τ (complexStructure τ *ᵥ y) = -(re ∘ realPeriod τ y) := by
    simp only [re_realPeriod, im_realPeriod, complexStructure, fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, mulVec_add, neg_mulVec, add_mulVec, mulVec_neg, mulVec_mulVec, ← mul_assoc,
      mul_nonsing_inv _ unit, one_mul, one_mulVec]
    constructor <;> abel
  exact funext fun i => Complex.ext (by simpa using congrFun this.1 i) (by simpa using congrFun this.2 i)

theorem commute_complexStructure (hτ : τ ∈ upperHalfSpace ι)
    (h : ∀ y, periodVector τ (γ *ᵥ y) = M *ᵥ periodVector τ y) :
    Commute (γ.map (Int.cast : ℤ → ℝ)) (complexStructure τ) ∧
      ∀ r : ℝ, (γ.map (Int.cast : ℤ → ℝ) - r • 1).det = 0 → (M - r • 1).det = 0 := by
  have inj := (realPeriod_bijective hτ).1
  have : realPeriod τ ∘ₗ (γ.map Int.cast).mulVecLin = M.mulVecLin.restrictScalars ℝ ∘ₗ realPeriod τ := by
    ext i : 2
    have := h (Pi.single i 1)
    rw [← realPeriod_intCast, ← realPeriod_intCast] at this
    change realPeriod τ (γ.map Int.cast *ᵥ Pi.single i 1) = M *ᵥ realPeriod τ (Pi.single i 1)
    convert this <;> simp [Pi.single_apply]
  have real (y) : realPeriod τ (γ.map Int.cast *ᵥ y) = M *ᵥ realPeriod τ y := DFunLike.congr_fun this y
  refine ⟨ext_iff_mulVec.2 fun y => inj ?_, fun r hr => ?_⟩
  · simp only [← mulVec_mulVec, real, realPeriod_complexStructure hτ, mulVec_smul]
  · obtain ⟨y, ne, hy⟩ := exists_mulVec_eq_zero_iff.2 hr
    exact exists_mulVec_eq_zero_iff.1 ⟨_, (map_ne_zero_iff _ inj).2 ne,
      by simpa [sub_mulVec, smul_mulVec, real] using congrArg (realPeriod τ) hy⟩

end IsogenyBounds
open IsogenyBounds

theorem HasMultiplier.moebius_mem [DecidableEq ι] (hγ : HasMultiplier c γ) (hc : 0 < c)
    (hτ : τ ∈ upperHalfSpace ι) : IsUnit (denom γ τ).det ∧ moebius γ τ ∈ upperHalfSpace ι ∧
      ∀ y, periodVector (moebius γ τ) (γ *ᵥ y) = ((c : ℂ) • (denom γ τ)⁻¹ᵀ) *ᵥ periodVector τ y :=
  have h := moebius_spec hγ hc hτ
  ⟨h.1, h.2.1, h.2.2.1⟩

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {G : Type} [Group G]
  {Λ : Subgroup G} [MulSemiringAction G F] [SMulCommClass G ℂ F] {x : F} {u : ι → F}

theorem IsNormalised.exists_homomorphism {u' : ι → F} (h : IsNormalised c x u τ) (h' : IsNormalised c' x u' τ')
    (hu : ∀ i, u' i ∈ Submodule.span ℂ (Set.range u)) :
    ∃ (M : Matrix ι ι ℂ) (γ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ), (∀ i, ∑ j, M i j • u j = u' i) ∧
      ∀ y, periodVector τ' (γ *ᵥ y) = ((c : ℂ) • M) *ᵥ periodVector τ y := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℂ, ∀ i, ∑ j, M i j • u j = u' i :=
    Classical.skolem.1 fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hu i)
  refine ⟨M, exists_and_left.2 ⟨hM, exists_intMatrix fun y => h'.periodGroup_le ?_⟩⟩
  rw [← funext hM, periodGroup_sum_smul h.holomorphic]
  exact ⟨_, h.smul_mem_periodGroup y, by simp [smul_mulVec]⟩

theorem exists_isPrymBasis_card [Fintype G] (Λ : Subgroup G) [Λ.Normal] (hx : Transcendental ℂ x)
    (hG : ∀ γ : G, γ • x = x) :
    ∃ (h : ℕ) (u : Fin h → F) (τ : Matrix (Fin h) (Fin h) ℂ), IsPrymBasis Λ (Nat.card G) x u τ := by
  obtain ⟨W, _, _, _, L, m, hm⟩ : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
    (_ : FiniteDimensional ℂ W) (L : AddSubgroup W) (m : (surface F).Map L), IsJacobian m :=
    ⟨_, _, _, inferInstance, exists_isJacobian (surface F)⟩
  have := hm.principal.1
  obtain ⟨D, hol, hD⟩ : ∃ D : W →ₗ⋆[ℂ] F, (∀ w, D w ∈ sections (canonicalDivisor ℂ x)) ∧
      ∀ w, form x (D w) = m.curve.form w := by
    choose D hol hD using fun w => exists_form_eq hx (m.curve.form_hol w)
    refine ⟨⟨⟨D, fun v w => form_injective hx ((map_add (formMap x) ⟨_, hol v⟩ ⟨_, hol w⟩).trans ?_).symm⟩,
      fun r w => form_injective hx ((map_smul (formMap x) _ ⟨_, hol w⟩).trans ?_).symm⟩, hol, hD⟩ <;>
      ext <;> simp [hD, curve_form_apply, mul_comm]
  have inj : Function.Injective D := fun v w h => hm.form_injective (by rw [← hD, h, hD])
  have range : LinearMap.range D = sections (canonicalDivisor ℂ x) :=
    le_antisymm (Set.range_subset_iff.2 hol) fun f hf =>
      (hm.exists_form _ (holAt_form hf)).imp fun w hw => form_injective hx ((hD w).trans hw)
  let σ := MulSemiringAction.toAlgEquiv ℂ F (G := G)
  have fixed (γ) : σ γ x = x := hG γ
  choose ρ hρ using fun γ w => range.ge (fixed γ ▸ algEquiv_mem_sections (σ γ) hx (hol w))
  have unitary (γ v w) : ⟪ρ γ v, ρ γ w⟫_ℂ = ⟪v, w⟫_ℂ := by
    simpa only [← hm.minimal _ _, AbcNumberFields.Torelli.Curve.gram, fixed, ← hρ, hD]
      using int_form_algEquiv (σ γ) (hol v) (hol w)
  have adjoint (γ v w) : ⟪ρ γ v, w⟫_ℂ = ⟪v, ρ γ⁻¹ w⟫_ℂ := by
    rw [← unitary γ v, show ρ γ (ρ γ⁻¹ w) = w from inj (by simp [hρ, σ])]
  have lattice (γ) {l} (hl : l ∈ L) : ρ γ l ∈ L := hm.mem_iff.2 fun P I hI => by
    obtain ⟨J, hJ, h⟩ := exists_joins_of_isIso (isIso_comapHomeomorph (σ γ)) hI
    have := form_algEquiv (σ γ) (hol l)
    rw [fixed, ← hρ, hD, hD] at this
    rw [this, h]
    exact hm.mem_iff.1 hl _ J hJ
  obtain ⟨a, ha⟩ := exists_isProjector Λ
  let K := (prymPart Λ ℂ F).comap D
  have sum (w) : D (∑ γ, a γ • ρ γ w) = ∑ γ, a γ • γ • D w := by simp only [map_sum, map_zsmul, hρ]; rfl
  have projection (l) : Nat.card G • K.starProjection l = ∑ γ, a γ • ρ γ l := by
    rw [← map_nsmul]
    refine K.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.mem_comap.2 (sum l ▸ ha.sum_mem ℂ _))
      fun w hw => ?_
    have : ∑ γ, a γ • ρ γ w = Nat.card G • w := inj (by rw [sum, map_nsmul, (ha.mem_iff ℂ F _).1 hw])
    rw [inner_sub_left, sub_eq_zero, inner_smul_left_eq_smul, ← inner_smul_right_eq_smul, ← this, sum_inner,
      inner_sum]
    exact Fintype.sum_equiv (.inv G) _ _ fun γ => by
      simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul, adjoint, ha.inv]
  obtain ⟨h, τ, e, he, hK, mem⟩ := exists_isPolarised_of_starProjection hm.principal (Nat.card_pos (α := G))
    (K := K) fun l hl => projection l ▸ sum_mem fun γ _ => zsmul_mem (lattice γ hl) _
  refine ⟨h, D ∘ e ∘ fun i => imPart τ i, τ,
    (hm.isNormalised_iff hx fun _ => hol _).2 ⟨e, he, mem, fun _ => (hD _).symm⟩, hG, ?_⟩
  have top : Submodule.span ℂ (Set.range fun i => imPart τ i) = ⊤ :=
    eq_top_iff.2 fun z _ => (Submodule.mem_span_range_iff_exists_fun ℂ).2 (exists_sum_imPart he.mem z)
  rw [Set.range_comp, Set.range_comp, Submodule.span_image, Submodule.span_image, top, Submodule.map_top, hK,
    Submodule.map_comap_eq, range]

variable (F Λ) in
theorem exists_isPrymPeriod [Fintype G] [Λ.Normal] (hG : IsPGroup p G) :
    ∃ (h : ℕ) (τ : Matrix (Fin h) (Fin h) ℂ), IsPrymPeriod F p Λ τ := by
  obtain ⟨x, fixed, hx⟩ : ∃ x : F, (∀ γ : G, γ • x = x) ∧ ¬IsAlgebraic ℂ x := by
    by_contra! h
    obtain ⟨y, hy, -⟩ := IsFunctionField.exists_transcendental (k := ℂ) (F := F)
    have : Algebra.IsInvariant ℂ F G := ⟨fun x hx => by_contra fun ne =>
      transcendental_iff_notMem_range.2 ne (h x hx)⟩
    exact hy ((Algebra.IsInvariant.isIntegral ℂ F G).1 y).isAlgebraic
  obtain ⟨h, u, τ, hu⟩ := exists_isPrymBasis_card Λ hx fixed
  obtain ⟨k, hk⟩ := hG.exists_card_eq
  exact ⟨h, τ, k, x, u, hk ▸ hu⟩

theorem IsPrymPeriod.card_eq {τ' : Matrix ι' ι' ℂ} (h : IsPrymPeriod F p Λ τ) (h' : IsPrymPeriod F p Λ τ') :
    Fintype.card ι = Fintype.card ι' := by
  obtain ⟨⟨k, x, u, h⟩, k', x', u', h'⟩ := h, h'
  replace h' := h'.mul_derivative h.transcendental h.invariant
  rw [← finrank_span_eq_card (h.linearIndependent (NeZero.pos _)),
    ← finrank_span_eq_card (h'.linearIndependent (NeZero.pos _)), h.span_eq, h'.span_eq]

variable [DecidableEq ι]

theorem IsPrymBasis.moebius (h : IsPrymBasis Λ c' x u τ) (hγ : HasMultiplier c γ) (hc : 0 < c) :
    IsPrymBasis Λ (c * c') x (fun i => ∑ j, (c * (denom γ τ)⁻¹ j i) • u j) (moebius γ τ) := by
  obtain ⟨unit, mem, period, im⟩ := moebius_spec hγ hc h.mem
  set M := (c : ℂ) • (denom γ τ)⁻¹ᵀ
  change IsPrymBasis Λ _ x (fun i => ∑ j, M i j • u j) _
  have hol (i) : ∑ j, M i j • u j ∈ sections (canonicalDivisor ℂ x) :=
    sum_mem fun j _ => Submodule.smul_mem _ _ (h.holomorphic j)
  refine ⟨⟨mem, h.transcendental, hol, (exists_isAbelMap_iff mem hol).2 ?_, fun i j => ?_⟩, h.invariant, ?_⟩
  · rw [periodGroup_sum_smul h.holomorphic]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, rfl⟩ := h.periodGroup_le hz
    exact ⟨_, period y⟩
  · rw [int_form_sum_smul h.holomorphic (A := (c' : ℂ) • imPart τ) h.gram]
    change _ = _ * imPart _ i j
    simp [im, M, mul_assoc]
  · have inv : ((c : ℂ)⁻¹ • (denom γ τ)ᵀ) * M = 1 := by simp [M, hc.ne', ← transpose_mul, nonsing_inv_mul _ unit]
    rw [← h.span_eq]
    refine Submodule.span_eq_span ?_ ?_ <;> rintro _ ⟨i, rfl⟩ <;>
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ?_
    · exact ⟨M i, rfl⟩
    refine ⟨((c : ℂ)⁻¹ • (denom γ τ)ᵀ) i, ?_⟩
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← mul_apply, inv]
    simp [one_apply]

theorem IsPrymPeriod.iff_moebius (h : IsPrymPeriod F p Λ τ) :
    IsPrymPeriod F p Λ τ' ↔ ∃ k γ, HasMultiplier (p ^ k) γ ∧ τ' = moebius γ τ := by
  obtain ⟨k, x, u, h⟩ := h
  refine ⟨fun ⟨k', x', u', h'⟩ => ?_,
    fun ⟨k', γ, hγ, eq⟩ => ⟨k' + k, x, by rw [eq, pow_add]; exact ⟨_, h.moebius hγ (NeZero.pos _)⟩⟩⟩
  replace h' := h'.mul_derivative h.transcendental h.invariant
  obtain ⟨M, γ, hM, hγ⟩ := h.exists_homomorphism h'.toIsNormalised
    fun i => (h'.span_eq.trans h.span_eq.symm).le (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨k + k', γ, eq_moebius (NeZero.pos _) h.mem h'.mem (Matrix.ext fun i j => ?_) hγ⟩
  have := int_form_sum_smul h.holomorphic (A := ((p ^ k : ℕ) : ℂ) • imPart τ) h.gram M i j
  rw [hM, hM, h'.gram] at this
  simpa [pow_add, mul_assoc, imPart, NeZero.ne p] using this.symm

theorem IsPrymPeriod.exists_endomorphism [Fintype G] [Λ.Normal] (h : IsPrymPeriod F p Λ τ) {σ : G}
    (hσ : σ ^ 2 ∉ Λ) :
    ∃ a : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, Commute (a.map (Int.cast : ℤ → ℝ)) (complexStructure τ) ∧
      ∀ r : ℝ, (a.map (Int.cast : ℤ → ℝ) - r • 1).det ≠ 0 := by
  obtain ⟨k, x, u, h⟩ := h
  have pos := NeZero.pos (p ^ k)
  generalize p ^ k = c at h pos
  have h' : IsNormalised c x (σ • u ·) τ := by
    simpa [h.invariant] using h.toIsNormalised.algEquiv (MulSemiringAction.toAlgEquiv ℂ F σ)
  have prym (i) : u i ∈ prymPart Λ ℂ F := (h.span_eq.le (Submodule.subset_span ⟨i, rfl⟩)).2
  obtain ⟨M, a, hM, ha⟩ := h.exists_homomorphism h' fun i => h.span_eq.ge ⟨h'.holomorphic i,
    (mem_prymPart Λ).2 fun γ hγ => by
      have := (mem_prymPart Λ).1 (prym i) (σ⁻¹ * γ * σ⁻¹⁻¹) fun h => hγ (by simpa using ‹Λ.Normal›.mem_comm h)
      simp only [conj_pow] at this
      simpa [mul_smul, ← Finset.smul_sum, smul_eq_zero_iff_eq] using this⟩
  obtain ⟨comm, eigenvalue⟩ := commute_complexStructure h.mem ha
  refine ⟨a, comm, fun r hr => ?_⟩
  obtain ⟨w, ne, hw⟩ := exists_vecMul_eq_zero_iff.2 (eigenvalue r hr)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ j, ∑ i, w i * M i j = s * w j := ⟨r / c, fun j => by
    have : c * (w ᵥ* M) j = r * w j := by simpa [vecMul_sub, vecMul_smul, sub_eq_zero] using congrFun hw j
    rwa [ofReal_div, div_mul_eq_mul_div, eq_div_iff (by simpa using pos.ne'), mul_comm]⟩
  let f := ∑ i, w i • u i
  have eigen : σ • f = (s : ℂ) • f := by
    simp only [f, Finset.smul_sum, smul_comm σ (w _), ← hM, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hs]
  have pow (n : ℕ) : σ ^ n • f = (s : ℂ) ^ n • f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, eigen, smul_comm, ih, pow_succ', mul_smul]
  have mem : f ∈ prymPart Λ ℂ F := sum_mem fun i _ => Submodule.smul_mem _ _ (prym i)
  have zero := (mem_prymPart Λ).1 mem _ hσ
  simp only [← pow_mul, pow, ← Finset.sum_smul] at zero
  refine ne (funext (Fintype.linearIndependent_iff.1 (h.linearIndependent pos) w
    ((smul_eq_zero.1 zero).resolve_left ?_)))
  simp only [pow_mul]
  exact_mod_cast (geom_sum_pos (sq_nonneg s) (Nat.card_pos (α := G)).ne').ne'

end MainClauses.AnabelianReciprocity.Forms.Prym
