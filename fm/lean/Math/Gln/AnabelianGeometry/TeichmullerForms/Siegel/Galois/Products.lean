import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {n n' μ : Type} {R : Type*} [CommRing R] {σ : ℂ ≃+* ℂ}

def sumMatrix (u : Matrix (n ⊕ n) (n ⊕ n) R) (v : Matrix (n' ⊕ n') (n' ⊕ n') R) :
    Matrix ((n ⊕ n') ⊕ n ⊕ n') ((n ⊕ n') ⊕ n ⊕ n') R :=
  reindex (.sumSumSumComm n n n' n') (.sumSumSumComm n n n' n') (fromBlocks u 0 0 v)

variable (μ) in
def powMatrix [DecidableEq μ] (u : Matrix (n ⊕ n) (n ⊕ n) R) : Matrix (n × μ ⊕ n × μ) (n × μ ⊕ n × μ) R :=
  reindex (.sumProdDistrib n n μ) (.sumProdDistrib n n μ) (blockDiagonal fun _ => u)

theorem sumMatrix_ofInt (U : Matrix (n ⊕ n) (n ⊕ n) ℤ) (V : Matrix (n' ⊕ n') (n' ⊕ n') ℤ) :
    sumMatrix (ofInt R U) (ofInt R V) = ofInt R (sumMatrix U V) := by
  rw [sumMatrix, sumMatrix, ofInt_reindex]
  simp [ofInt, fromBlocks_map]

variable [Fintype n] [Fintype n'] {τ₁ τ₁' : Matrix n n ℂ} {τ₂ τ₂' : Matrix n' n' ℂ}

theorem sumMatrix_mulVec (u : Matrix (n ⊕ n) (n ⊕ n) R) (v : Matrix (n' ⊕ n') (n' ⊕ n') R) (y) :
    (sumMatrix u v *ᵥ y) ∘ Sum.map .inl .inl = u *ᵥ y ∘ Sum.map .inl .inl ∧
      (sumMatrix u v *ᵥ y) ∘ Sum.map .inr .inr = v *ᵥ y ∘ Sum.map .inr .inr := by
  constructor <;> ext (i | i) <;> simp [sumMatrix, mulVec, dotProduct]

theorem fromBlocks_mem (h₁ : τ₁ ∈ upperHalfSpace n) (h₂ : τ₂ ∈ upperHalfSpace n') :
    fromBlocks τ₁ 0 0 τ₂ ∈ upperHalfSpace _ := by
  have hs : (fromBlocks τ₁ 0 0 τ₂).IsSymm := h₁.1.fromBlocks (by simp) h₂.1
  refine ⟨hs, .of_dotProduct_mulVec_pos (Matrix.ext fun i j => congrArg Complex.im (hs.apply i j)) fun x hx => ?_⟩
  have : star x ⬝ᵥ (fromBlocks τ₁ 0 0 τ₂).map Complex.im *ᵥ x =
      star (x ∘ .inl) ⬝ᵥ τ₁.map Complex.im *ᵥ x ∘ .inl + star (x ∘ .inr) ⬝ᵥ τ₂.map Complex.im *ᵥ x ∘ .inr := by
    simp [mulVec, dotProduct]
  rw [this]
  obtain ⟨i | i, hi⟩ := Function.ne_iff.1 hx
  · exact add_pos_of_pos_of_nonneg (h₁.2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩))
      (h₂.2.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (h₁.2.posSemidef.dotProduct_mulVec_nonneg _)
      (h₂.2.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨i, hi⟩))

theorem ratTheta_fromBlocks (h₁ : τ₁ ∈ upperHalfSpace n) (h₂ : τ₂ ∈ upperHalfSpace n') (y) :
    ratTheta (fromBlocks τ₁ 0 0 τ₂) y =
      ratTheta τ₁ (y ∘ Sum.map .inl .inl) * ratTheta τ₂ (y ∘ Sum.map .inr .inr) := by
  simp only [ratTheta, realTheta]
  rw [tsum_mul_tsum_of_summable_norm, ← (Equiv.sumArrowEquivProdArrow n n' ℤ).tsum_eq]
  · refine tsum_congr fun m => ?_
    rw [← e_add, add_add_add_comm, ← add_div]
    simp [dotProduct, mulVec]
  · refine (summable_gaussian h₁ fun i => -y (.inr (.inl i))).congr fun m => ?_
    simp [Theta.norm_e, sub_eq_add_neg]
  · refine (summable_gaussian h₂ fun i => -y (.inr (.inr i))).congr fun m => ?_
    simp [Theta.norm_e, sub_eq_add_neg]

theorem adelicTheta_fromBlocks (h₁ : τ₁ ∈ upperHalfSpace n) (h₂ : τ₂ ∈ upperHalfSpace n') (y u v) :
    adelicTheta (fromBlocks τ₁ 0 0 τ₂) y (sumMatrix u v) =
      adelicTheta τ₁ (y ∘ Sum.map .inl .inl) u * adelicTheta τ₂ (y ∘ Sum.map .inr .inr) v := by
  induction u using denseRange_ofInt.induction_on with
  | hp => exact isClosed_eq (by unfold sumMatrix; fun_prop) (by fun_prop)
  | ih U => induction v using denseRange_ofInt.induction_on with
    | hp => exact isClosed_eq (by unfold sumMatrix; fun_prop) (by fun_prop)
    | ih V =>
      simp only [sumMatrix_ofInt, adelicTheta_ofInt, ratTheta_fromBlocks h₁ h₂]
      simp only [← sumMatrix_ofInt, sumMatrix_mulVec]

variable {u₁ : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing} {u₂ : Matrix (n' ⊕ n') (n' ⊕ n') ProfiniteIntegerRing}

theorem IsConjugate.sum (h₁ : IsConjugate σ τ₁ τ₁' u₁) (h₂ : IsConjugate σ τ₂ τ₂' u₂) :
    IsConjugate σ (fromBlocks τ₁ 0 0 τ₂) (fromBlocks τ₁' 0 0 τ₂') (sumMatrix u₁ u₂) := by
  obtain ⟨κ₁, n₁, k₁⟩ := h₁.eq
  obtain ⟨κ₂, n₂, k₂⟩ := h₂.eq
  refine ⟨fromBlocks_mem h₁.source h₂.source, fromBlocks_mem h₁.target h₂.target, fun y z => ?_, _,
    mul_ne_zero n₁ n₂, fun y => ?_⟩
  · have (y z : (n ⊕ n') ⊕ n ⊕ n' → ProfiniteIntegerRing) : pairing y z = pairing (y ∘ Sum.map .inl .inl) (z ∘ Sum.map .inl .inl) +
        pairing (y ∘ Sum.map .inr .inr) (z ∘ Sum.map .inr .inr) := Fintype.sum_sum_type _
    simp only [this, sumMatrix_mulVec, h₁.scales _ _, h₂.scales _ _, mul_add]
  · rw [ratTheta_fromBlocks h₁.source h₂.source, adelicTheta_fromBlocks h₁.target h₂.target, map_mul, k₁, k₂,
      mul_mul_mul_comm]

theorem IsConjugate.pow (h : IsConjugate σ τ₁ τ₁' u₁) (k : ℕ) :
    IsConjugate σ (blockDiagonal fun _ => τ₁) (blockDiagonal fun _ => τ₁') (powMatrix (Fin (k + 1)) u₁) := by
  have transport {a b : Type} [Fintype a] [Fintype b] (f : a ≃ b) {τ τ' u t t' v}
      (h : IsConjugate σ τ τ' u) (h₁ : ∀ i j, t (f i) (f j) = τ i j ∧ t' (f i) (f j) = τ' i j)
      (h₂ : ∀ i j, v (f.sumCongr f i) (f.sumCongr f j) = u i j) : IsConjugate σ t t' v := by
    convert h.reindex f <;> refine Matrix.ext fun i j => ?_
    · simpa using (h₁ (f.symm i) (f.symm j)).1
    · simpa using (h₁ (f.symm i) (f.symm j)).2
    · rw [reindex_apply, submatrix_apply, ← h₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction k with
  | zero =>
    refine transport (Equiv.prodUnique n (Fin 1)).symm h (by simp) ?_
    rintro (i | i) (j | j) <;> simp [powMatrix]
  | succ k ih =>
    let f : n ⊕ n × Fin (k + 1) ≃ n × Fin (k + 2) :=
      ⟨Sum.elim (·, 0) fun i => (i.1, i.2.succ), fun i => i.2.cases (.inl i.1) fun j => .inr (i.1, j),
        by rintro (i | i) <;> rfl, by rintro ⟨i, j⟩; cases j using Fin.cases <;> rfl⟩
    refine transport f (h.sum ih) ?_ ?_
    · rintro (i | i) (j | j) <;> simp [f, blockDiagonal_apply, (Fin.succ_ne_zero _).symm]
    · rintro ((i | i) | i | i) ((j | j) | j | j) <;>
        simp [f, powMatrix, sumMatrix, blockDiagonal_apply, (Fin.succ_ne_zero _).symm]

variable [DecidableEq n] [DecidableEq n']

theorem im_mul_inv (h : τ₁ ∈ upperHalfSpace n) : τ₁.map Complex.im * (τ₁.map Complex.im)⁻¹ = 1 :=
  mul_nonsing_inv _ h.2.det_pos.ne'.isUnit

theorem complexStructure_fromBlocks (h₁ : τ₁ ∈ upperHalfSpace n) (h₂ : τ₂ ∈ upperHalfSpace n') :
    complexStructure (fromBlocks τ₁ 0 0 τ₂) = sumMatrix (complexStructure τ₁) (complexStructure τ₂) := by
  rw [complexStructure, inv_eq_right_inv (B := fromBlocks (τ₁.map Complex.im)⁻¹ 0 0 (τ₂.map Complex.im)⁻¹)
    (by simp [fromBlocks_map, fromBlocks_multiply, im_mul_inv h₁, im_mul_inv h₂])]
  simp only [fromBlocks_map, fromBlocks_multiply]
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [sumMatrix, complexStructure]

theorem complexStructure_blockDiagonal [Fintype μ] [DecidableEq μ] (h : τ₁ ∈ upperHalfSpace n) :
    complexStructure (blockDiagonal fun _ => τ₁) = powMatrix μ (complexStructure τ₁) := by
  rw [complexStructure, blockDiagonal_map _ _ Complex.zero_im, blockDiagonal_map _ _ Complex.zero_re,
    inv_eq_right_inv (B := blockDiagonal fun _ => (τ₁.map Complex.im)⁻¹)
      (by rw [← blockDiagonal_mul, im_mul_inv h]; exact blockDiagonal_one)]
  simp only [← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_neg]
  ext (i | i) (j | j) <;> rfl

open Complex in
theorem complexStructure_mul_period (h : τ₁ ∈ upperHalfSpace n) :
    (complexStructure τ₁).map ofRealHom * fromRows τ₁ (1 : Matrix n n ℂ) = I • fromRows τ₁ (1 : Matrix n n ℂ) := by
  have hτ : τ₁ = ofRealHom.mapMatrix (τ₁.map re) + I • ofRealHom.mapMatrix (τ₁.map im) := by
    ext; simp [mul_comm I]
  have hW := congrArg ofRealHom.mapMatrix (mul_eq_one_comm.1 (im_mul_inv h))
  rw [complexStructure, fromBlocks_map, fromBlocks_mul_fromRows]
  simp only [← RingHom.mapMatrix_apply, map_mul, map_neg, map_add, map_one] at hW ⊢
  generalize ofRealHom.mapMatrix (τ₁.map re) = X, ofRealHom.mapMatrix (τ₁.map im) = Y,
    ofRealHom.mapMatrix (τ₁.map im)⁻¹ = W at hτ hW
  rw [show I • fromRows τ₁ (1 : Matrix n n ℂ) = fromRows (I • τ₁) (I • 1) by ext (i | i) j <;> rfl, hτ]
  simp only [mul_add, mul_smul_comm, mul_assoc, hW, mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul]
  congr 1 <;> abel

open Complex in
theorem commute_of_period (h₁ : τ₁ ∈ upperHalfSpace n) (h₂ : τ₂ ∈ upperHalfSpace n') {A} (M : Matrix n' n ℂ)
    (h : ofInt ℂ A * fromRows τ₁ (1 : Matrix n n ℂ) = fromRows τ₂ (1 : Matrix n' n' ℂ) * M) : IsHom τ₁ τ₂ A := by
  have key (Z : Matrix (n' ⊕ n') (n ⊕ n) ℝ) (hZ : Z.map ofRealHom * fromRows τ₁ (1 : Matrix n n ℂ) = 0) : Z = 0 := by
    have e₁ (i j) : ∑ k, Z i (.inl k) * τ₁ k j + Z i (.inr j) = 0 := by
      simpa [mul_apply, one_apply] using congrFun₂ hZ i j
    have e₂ : Z.toCols₁ * τ₁.map im = 0 := Matrix.ext fun i j => by simpa [mul_apply] using congrArg im (e₁ i j)
    have e₃ : Z.toCols₁ = 0 := by
      simpa [Matrix.mul_assoc, im_mul_inv h₁] using congrArg (· * (τ₁.map im)⁻¹) e₂
    have e₄ (i j) : Z i (.inl j) = 0 := congrFun₂ e₃ i j
    ext i (j | j)
    exacts [e₄ i j, by simpa [e₄] using e₁ i j]
  refine sub_eq_zero.1 (key _ ?_)
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ofInt_map, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, complexStructure_mul_period h₁, Matrix.mul_smul, h, ← Matrix.mul_assoc,
    complexStructure_mul_period h₂, Matrix.smul_mul, sub_self]

theorem IsConjugate.exists_hom (h₁ : IsConjugate σ τ₁ τ₁' u₁) (h₂ : IsConjugate σ τ₂ τ₂' u₂) {A}
    (hA : IsHom τ₁ τ₂ A) : ∃ A', IsHom τ₁' τ₂' A' ∧ u₂ * ofInt ProfiniteIntegerRing A = ofInt ProfiniteIntegerRing A' * u₁ := by
  let s := Equiv.sumSumSumComm n n n' n'
  obtain ⟨B, hB⟩ := (Matrix.reindex s s).surjective.exists.1 <|
    (h₁.sum h₂).exists_endomorphism (A := Matrix.reindex s s (fromBlocks 0 0 A 0)) <| by
      simp only [IsHom, complexStructure_fromBlocks h₁.source h₂.source, sumMatrix, s, ofInt_reindex,
        ← reindex_mul, EmbeddingLike.apply_eq_iff_eq]
      simpa [IsHom, ofInt, fromBlocks_map, fromBlocks_multiply] using hA
  simp only [IsHom, complexStructure_fromBlocks h₁.target h₂.target, sumMatrix, s, ofInt_reindex, ← reindex_mul,
    EmbeddingLike.apply_eq_iff_eq] at hB
  rw [← fromBlocks_toBlocks B] at hB
  simp only [ofInt, fromBlocks_map, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add] at hB
  exact ⟨_, hB.1.2.2.1, hB.2.2.2.1⟩

theorem IsConjugate.unique {v} (h : IsConjugate σ τ₁ τ₁' u₁) (h' : IsConjugate σ τ₁ τ₁' v) {q : ℕ} (hq : 3 ≤ q)
    (hc : Congr q v u₁) : v = u₁ := by
  obtain ⟨γ, hγ, he⟩ := h.exists_hom h' (A := 1) (by simp [IsHom])
  obtain ⟨w, -, hw, k⟩ := h.exists_inverse
  rw [ofInt_one, mul_one] at he
  have h₁ : ofInt ProfiniteIntegerRing γ = v * w := by rw [he, mul_assoc, hw, mul_one]
  have hs : Scales 1 γ := scales_iff.2 <| ofInt_injective <| by
    rw [one_smul, ofInt_mul, ofInt_mul, ofInt_transpose, ofInt_J, h₁, scales_iff.1 (h'.mul k).scales,
      show σ * σ.symm = 1 from mul_inv_cancel σ, map_one, one_smul]
  rw [he, eq_one_of_moebius_eq h.target hs (moebius_eq_of_commute h.target h.target hs hγ) hq
    (congr_ofInt.1 (by rw [h₁, ofInt_one, ← hw]; exact hc.mul (.refl w))), ofInt_one, one_mul]

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
