import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.PoissonSummation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
open Matrix Filter Topology
open Complex (re im I)

variable {n : Type} [Fintype n] [DecidableEq n] {τ τ' : Matrix n n ℂ}

omit [DecidableEq n] in
theorem dotProduct_mulVec_comm {M : Matrix n n ℝ} (h : M.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

theorem isUnit_det_im (hτ : τ ∈ upperHalfSpace n) : IsUnit (τ.map im).det := hτ.2.det_pos.ne'.isUnit

abbrev periods (τ : Matrix n n ℂ) : Matrix (n ⊕ n) n ℂ := fromRows τ 1

theorem map_mul_periods_eq_iff {ι : Type*} {A : Matrix ι (n ⊕ n) ℝ} {Z : Matrix ι n ℂ} :
    A.map Complex.ofRealHom * periods τ = Z ↔
      A * fromRows (τ.map re) (1 : Matrix n n ℝ) = Z.map re ∧
        A * fromRows (τ.map im) (0 : Matrix n n ℝ) = Z.map im := by
  simp [← Matrix.ext_iff, Complex.ext_iff, forall_and, mul_apply, one_apply]

theorem eq_of_mul_periods (hτ : τ ∈ upperHalfSpace n) {ι : Type*} {A B : Matrix ι (n ⊕ n) ℝ}
    (h : A.map Complex.ofRealHom * periods τ = B.map Complex.ofRealHom * periods τ) : A = B := by
  obtain ⟨h₁, h₂⟩ := map_mul_periods_eq_iff.1 h
  obtain ⟨h₃, h₄⟩ := (map_mul_periods_eq_iff (τ := τ) (A := B)).1 rfl
  rw [← h₃] at h₁
  rw [← h₄] at h₂
  rw [← fromCols_toCols A, ← fromCols_toCols B] at h₁ h₂ ⊢
  simp only [fromCols_mul_fromRows] at h₁ h₂
  have : A.toCols₁ = B.toCols₁ := by
    simpa [mul_nonsing_inv_cancel_right _ _ (isUnit_det_im hτ)] using congrArg (· * (τ.map im)⁻¹) h₂
  exact congrArg₂ _ this (by simpa [this] using h₁)

theorem complexStructure_mul_periods (hτ : τ ∈ upperHalfSpace n) :
    (complexStructure τ).map Complex.ofRealHom * periods τ = I • periods τ := by
  simp only [map_mul_periods_eq_iff, complexStructure, fromBlocks_mul_fromRows, mul_assoc,
    nonsing_inv_mul _ (isUnit_det_im hτ)]
  constructor <;> ext (i | i) j <;> simp [one_apply, apply_ite re, apply_ite im]

theorem complexStructure_mul_self (hτ : τ ∈ upperHalfSpace n) :
    complexStructure τ * complexStructure τ = -1 := by
  refine eq_of_mul_periods hτ ?_
  rw [Matrix.map_mul, Matrix.mul_assoc, complexStructure_mul_periods hτ, Matrix.mul_smul,
    complexStructure_mul_periods hτ, smul_smul]
  simp [Matrix.map_neg]

def metric (τ : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
    (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re)

def lengthSq (τ : Matrix n n ℂ) (w : n ⊕ n → ℝ) : ℝ := w ⬝ᵥ metric τ *ᵥ w

theorem dotProduct_metric (y z : n ⊕ n → ℝ) :
    y ⬝ᵥ metric τ *ᵥ z = pairing y (complexStructure τ *ᵥ z) := by
  rw [pairing_eq_dotProduct, ← vecMul_transpose (J n ℝ), ← dotProduct_mulVec, mulVec_mulVec]
  simp [J, metric, complexStructure, fromBlocks_transpose, fromBlocks_multiply, -neg_add_rev]

theorem lengthSq_elim (hτ : τ ∈ upperHalfSpace n) (a b : n → ℝ) : lengthSq τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have (x : n → ℝ) : τ.map re *ᵥ b ⬝ᵥ x = b ⬝ᵥ τ.map re *ᵥ x := by
    rw [dotProduct_comm, dotProduct_mulVec_comm (hτ.1.map re)]
  simp [lengthSq, metric, fromBlocks_mulVec, neg_mulVec, add_mulVec, mulVec_sub, this, mul_assoc]
  ring

theorem isSymm_metric (hτ : τ ∈ upperHalfSpace n) : (metric τ).IsSymm := by
  simp [Matrix.IsSymm, metric, fromBlocks_transpose, transpose_nonsing_inv, (hτ.1.map re).eq,
    (hτ.1.map im).eq, mul_assoc]

theorem posDef_metric (hτ : τ ∈ upperHalfSpace n) : (metric τ).PosDef := by
  refine .of_dotProduct_mulVec_pos (isSymm_metric hτ) fun w hw => ?_
  change 0 < lengthSq τ w
  obtain ⟨a, b, rfl⟩ : ∃ a b, Sum.elim a b = w := ⟨_, _, Sum.elim_comp_inl_inr w⟩
  rw [lengthSq_elim hτ]
  rcases eq_or_ne b 0 with rfl | hb
  · simpa using isPositive_of_posDef hτ.2.inv a (by rintro rfl; simp at hw)
  · exact add_pos_of_nonneg_of_pos (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _)
      (isPositive_of_posDef hτ.2 b hb)

theorem lengthSq_nonneg (hτ : τ ∈ upperHalfSpace n) (w : n ⊕ n → ℝ) : 0 ≤ lengthSq τ w :=
  (posDef_metric hτ).posSemidef.dotProduct_mulVec_nonneg w

theorem lengthSq_add (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℝ) :
    lengthSq τ (y + z) = lengthSq τ y + lengthSq τ z + 2 * y ⬝ᵥ metric τ *ᵥ z := by
  simp only [lengthSq, mulVec_add, dotProduct_add, add_dotProduct,
    dotProduct_mulVec_comm (isSymm_metric hτ) z y]
  ring

theorem lengthSq_zsmul (N : ℤ) (m : n ⊕ n → ℤ) :
    lengthSq τ (Int.cast ∘ (N • m)) = N ^ 2 * lengthSq τ (Int.cast ∘ m) := by
  rw [show (Int.cast ∘ (N • m) : _ → ℝ) = (N : ℝ) • Int.cast ∘ m by ext; simp]
  simp [lengthSq, mulVec_smul, sq, mul_assoc]

theorem two_mul_pairing_le (hτ : τ ∈ upperHalfSpace n) (y z : n ⊕ n → ℝ) :
    2 * pairing y z ≤ lengthSq τ y + lengthSq τ z := by
  have h (x) : x ⬝ᵥ metric τ *ᵥ complexStructure τ *ᵥ z = -pairing x z := by
    rw [dotProduct_metric]
    simp [complexStructure_mul_self hτ, neg_mulVec, pairing_eq_dotProduct]
  have h' : lengthSq τ (complexStructure τ *ᵥ z) = lengthSq τ z := by
    rw [lengthSq, h, ← pairing_swap, lengthSq, dotProduct_metric]
  have := lengthSq_nonneg hτ (y + complexStructure τ *ᵥ z)
  rw [lengthSq_add hτ, h, h'] at this
  linarith

theorem tendsto_of_lengthSq {α : Type*} {l : Filter α} {σ : α → Matrix n n ℂ}
    (hσ : ∀ᶠ k in l, σ k ∈ upperHalfSpace n) (hτ : τ ∈ upperHalfSpace n)
    (h : ∀ m : n ⊕ n → ℤ,
      Tendsto (fun k => lengthSq (σ k) (Int.cast ∘ m)) l (𝓝 (lengthSq τ (Int.cast ∘ m)))) :
    Tendsto σ l (𝓝 τ) := by
  have hG (i j) : Tendsto (fun k => metric (σ k) i j) l (𝓝 (metric τ i j)) := by
    have h₁ (i : n ⊕ n) : Int.cast ∘ Pi.single i 1 = Pi.single i (1 : ℝ) := by
      ext; simp [Pi.single_apply]
    have h₂ (a b : n ⊕ n → ℤ) : (Int.cast ∘ (a + b) : _ → ℝ) = Int.cast ∘ a + Int.cast ∘ b := by
      ext; simp
    have := ((h (Pi.single i 1 + Pi.single j 1)).sub
      ((h (Pi.single i 1)).add (h (Pi.single j 1)))).div_const 2
    convert this.congr' (f₂ := fun k => metric (σ k) i j) (hσ.mono fun k hk => ?_) using 2
    · simp [h₁, h₂, lengthSq_add hτ]
    · simp [h₁, h₂, lengthSq_add hk]
  have h₁ : Tendsto (fun k => ((σ k).map im)⁻¹) l (𝓝 (τ.map im)⁻¹) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hG (.inl i) (.inl j)
  have h₂ : Tendsto (fun k => -(((σ k).map im)⁻¹ * (σ k).map re)) l (𝓝 (-((τ.map im)⁻¹ * τ.map re))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hG (.inl i) (.inr j)
  have h₃ := (continuousAt_matrix_inv (τ.map im)⁻¹ (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hτ.2.inv.det_pos.ne')).tendsto.comp h₁
  let F (q : Matrix n n ℝ × Matrix n n ℝ) : Matrix n n ℂ :=
    (-(q.1 * q.2)).map (↑) + I • q.1.map (↑)
  have hF {τ} (hτ : τ ∈ upperHalfSpace n) : F ((τ.map im)⁻¹⁻¹, -((τ.map im)⁻¹ * τ.map re)) = τ := by
    ext i j
    simp [F, nonsing_inv_nonsing_inv _ (isUnit_det_im hτ),
      mul_nonsing_inv_cancel_left _ _ (isUnit_det_im hτ), mul_comm I]
  exact (((by fun_prop : Continuous F).tendsto' _ _ (hF hτ)).comp (h₃.prodMk_nhds h₂)).congr'
    (hσ.mono fun _ => hF)

theorem eq_of_lengthSq (hτ' : τ' ∈ upperHalfSpace n) (hτ : τ ∈ upperHalfSpace n)
    (h : ∀ m : n ⊕ n → ℤ, lengthSq τ' (Int.cast ∘ m) = lengthSq τ (Int.cast ∘ m)) : τ' = τ :=
  tendsto_const_nhds_iff.1 <| tendsto_of_lengthSq (l := (⊤ : Filter Unit)) (.of_forall fun _ => hτ') hτ
    fun m => tendsto_const_nhds_iff.2 (h m)

open scoped ComplexOrder

theorem posDef_map_ofReal {M : Matrix n n ℝ} : (M.map Complex.ofRealHom).PosDef ↔ M.PosDef := by
  refine ⟨fun h => .of_dotProduct_mulVec_pos ?_ fun x hx => ?_, fun h => ?_⟩
  · ext i j
    simpa using h.1.apply i j
  · simpa [dotProduct, mulVec] using (Complex.pos_iff.1
      (h.dotProduct_mulVec_pos (x := fun i => x i) (by simpa [funext_iff] using hx))).1
  · obtain ⟨B, hB, rfl⟩ := exists_eq_transpose_mul h
    rw [Matrix.map_mul, show Bᵀ.map Complex.ofRealHom = (B.map Complex.ofRealHom)ᴴ by ext; simp]
    exact .conjTranspose_mul_self _ (mulVec_injective_of_isUnit
      (((isUnit_iff_isUnit_det B).2 hB.isUnit).map Complex.ofRealHom.mapMatrix))

theorem mem_symplecticGroup {R : Type*} [CommRing R] {u : Matrix (n ⊕ n) (n ⊕ n) R}
    (h : IsSimilitude 1 u) : u ∈ symplecticGroup n R := by
  simpa [SymplecticGroup.mem_iff', adjoint, ← mul_assoc, J_squared] using
    congrArg (J n R * ·) (adjoint_mul_self h)

variable {γ : Matrix (n ⊕ n) (n ⊕ n) ℤ} (hγ : γ ∈ symplecticGroup n ℤ) (hτ : τ ∈ upperHalfSpace n)
include hγ hτ

theorem moebius_spec : IsUnit (denom γ τ) ∧ (moebius γ τ).IsSymm ∧
    γ.map (Int.cast : ℤ → ℂ) * periods τ = periods (moebius γ τ) * denom γ τ ∧
    (denom γ τ)ᴴ * ((moebius γ τ).map im).map Complex.ofRealHom * denom γ τ =
      (τ.map im).map Complex.ofRealHom := by
  set g := γ.map (Int.cast : ℤ → ℂ)
  set D := denom γ τ
  obtain ⟨N, hN, hΩ⟩ : ∃ N, moebius γ τ = N * D⁻¹ ∧ g * periods τ = fromRows N D := by
    refine ⟨_, rfl, ?_⟩
    conv_lhs => rw [← fromBlocks_toBlocks g, fromBlocks_mul_fromRows, mul_one, mul_one]
    rfl
  have hg : gᵀ * J n ℂ * g = J n ℂ :=
    SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem hγ (Int.castRingHom ℂ))
  have hJ (P Q P' Q' : Matrix n n ℂ) (h : fromCols P Q * gᵀ = fromCols P' Q') :
      Q' * N - P' * D = Q * τ - P := by
    have : fromCols P' Q' * J n ℂ * fromRows N D = fromCols P Q * (gᵀ * J n ℂ * g) * periods τ := by
      simp only [← h, ← hΩ, Matrix.mul_assoc]
    rw [hg] at this
    simpa [J, fromCols_mul_fromBlocks, fromCols_mul_fromRows, sub_eq_add_neg] using this
  have him {σ : Matrix n n ℂ} (h : σ.IsSymm) : σ - σᴴ = (2 * I) • (σ.map im).map Complex.ofRealHom := by
    ext i j
    simp [h.apply i j, Complex.sub_conj, mul_right_comm]
  have h₁ := hJ τᵀ 1 Nᵀ Dᵀ (by simpa [transpose_fromRows] using congrArg transpose hΩ)
  have h₂ := hJ τᴴ 1 Nᴴ Dᴴ (by
    simpa [conjTranspose_fromRows_eq_fromCols_conjTranspose, show gᴴ = gᵀ by ext; simp [g]] using
      congrArg conjTranspose hΩ)
  rw [one_mul, him hτ.1] at h₂
  have hD : IsUnit D.det := isUnit_iff_ne_zero.2 fun h => by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h
    refine ((posDef_map_ofReal.2 hτ.2).dotProduct_mulVec_pos hv).ne' ?_
    have := congrArg (star v ⬝ᵥ · *ᵥ v) h₂.symm
    simp only [sub_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_mulVec _ Dᴴ, ← star_mulVec, h] at this
    simpa [smul_mulVec] using this
  have hD' := (isUnit_iff_isUnit_det D).2 hD
  obtain rfl : N = moebius γ τ * D := by rw [hN, nonsing_inv_mul_cancel_right _ _ hD]
  have hs : (moebius γ τ).IsSymm := by
    rw [one_mul, hτ.1.eq, sub_self, sub_eq_zero, transpose_mul, mul_assoc] at h₁
    exact hD'.mul_right_cancel (((isUnit_transpose D).2 hD').mul_left_cancel h₁.symm)
  refine ⟨hD', hs, by simp [hΩ], smul_right_injective _ (by simp : 2 * I ≠ 0) ?_⟩
  dsimp only
  rw [← h₂, ← smul_mul_assoc, ← mul_smul_comm, ← him hs, conjTranspose_mul]
  noncomm_ring

theorem moebius_mem : moebius γ τ ∈ upperHalfSpace n := by
  obtain ⟨hD, hs, -, h⟩ := moebius_spec hγ hτ
  refine ⟨hs, posDef_map_ofReal.1 ((IsUnit.posDef_star_left_conjugate_iff hD).1 ?_)⟩
  rw [star_eq_conjTranspose, h]
  exact posDef_map_ofReal.2 hτ.2

theorem det_im_moebius : ‖(denom γ τ).det‖ ^ 2 * ((moebius γ τ).map im).det = (τ.map im).det := by
  have := congrArg det (moebius_spec hγ hτ).2.2.2
  simp only [det_mul, det_conjTranspose, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  rw [mul_right_comm, Complex.star_def, Complex.conj_mul'] at this
  exact Complex.ofReal_injective (by simpa using this)

theorem complexStructure_moebius :
    complexStructure (moebius γ τ) * γ.map (Int.cast : ℤ → ℝ) = γ.map (Int.cast : ℤ → ℝ) * complexStructure τ := by
  have h : (γ.map (Int.cast : ℤ → ℝ)).map Complex.ofRealHom * periods τ = _ :=
    (moebius_spec hγ hτ).2.2.1
  refine eq_of_mul_periods hτ ?_
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    complexStructure_mul_periods hτ, Matrix.mul_smul, h, ← Matrix.mul_assoc,
    complexStructure_mul_periods (moebius_mem hγ hτ), Matrix.smul_mul]

theorem lengthSq_moebius (w : n ⊕ n → ℝ) : lengthSq (moebius γ τ) (γ.map (↑) *ᵥ w) = lengthSq τ w := by
  have : adjoint (γ.map (Int.cast : ℤ → ℝ)) * γ.map (↑) = 1 := by
    rw [adjoint, neg_mul]
    exact SymplecticGroup.inv_left_mul_aux (SymplecticGroup.map_mem hγ (Int.castRingHom ℝ))
  rw [lengthSq, lengthSq, dotProduct_metric, dotProduct_metric, mulVec_mulVec,
    complexStructure_moebius hγ hτ, ← mulVec_mulVec, ← pairing_adjoint, mulVec_mulVec, this, one_mulVec]

end MainClauses.AnabelianReciprocity.Forms.Siegel.Theta
