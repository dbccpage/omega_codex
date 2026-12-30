import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalConverseTensorDual
variable {x : LF} {n m l : ℕ}

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl

theorem mul_inv_one (V : WD x n) (w : x.W) : V.ρ w * V.ρ w⁻¹ = 1 := by rw [← map_mul]; simp
theorem inv_mul_one (V : WD x n) (w : x.W) : V.ρ w⁻¹ * V.ρ w = 1 := by rw [← map_mul]; simp

theorem mem_inv (U : WD x n) (c : Fin n → ℂ) : c ∈ U.inv ↔ ∀ w, deg w = 0 → U.ρ w *ᵥ c = c := by
  simp [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

theorem line_of_inv (U : WD x n) (Φ : x.W) (hΦ : deg Φ = -1) (h : U.inv ≠ ⊥) :
    ∃ c, c ≠ 0 ∧ ∀ w, ∃ μ : ℂ, U.ρ w *ᵥ c = μ • c := by
  have st : ∀ a ∈ U.inv, (U.ρ Φ).mulVecLin a ∈ U.inv := by
    intro a ha
    rw [mem_inv] at ha ⊢
    intro w hw
    have hz : deg (Φ⁻¹ * w * Φ) = 0 := by
      have h0 : deg (Φ⁻¹ * Φ) = 0 := by rw [inv_mul_cancel]; rfl
      rw [deg_mul] at h0
      rw [deg_mul, deg_mul, hw]; omega
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul]
    have : w * Φ = Φ * (Φ⁻¹ * w * Φ) := by group
    rw [this, map_mul, ← Matrix.mulVec_mulVec, ha _ hz]
  have : Nontrivial U.inv := Submodule.nontrivial_iff_ne_bot.2 h
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((U.ρ Φ).mulVecLin.restrict st)
  obtain ⟨c, hc⟩ := hμ.exists_hasEigenvector
  have hc0 : (c : Fin n → ℂ) ≠ 0 := fun e => hc.2 (Subtype.ext e)
  have hcΦ : U.ρ Φ *ᵥ (c : Fin n → ℂ) = μ • (c : Fin n → ℂ) := by
    have := congrArg Subtype.val hc.apply_eq_smul
    simpa using this
  have hμ0 : μ ≠ 0 := by
    intro e
    apply hc0
    have := congrArg (U.ρ Φ⁻¹ *ᵥ ·) hcΦ
    simpa [e, Matrix.mulVec_mulVec, inv_mul_one] using this
  have hci : U.ρ Φ⁻¹ *ᵥ (c : Fin n → ℂ) = μ⁻¹ • (c : Fin n → ℂ) := by
    have := congrArg (U.ρ Φ⁻¹ *ᵥ ·) hcΦ
    simp only [Matrix.mulVec_mulVec, inv_mul_one, Matrix.one_mulVec, Matrix.mulVec_smul] at this
    conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ hμ0, one_smul]
  have pw : ∀ k : ℤ, deg (Φ ^ k) = -k ∧ ∃ ν : ℂ, U.ρ (Φ ^ k) *ᵥ (c : Fin n → ℂ) = ν • (c : Fin n → ℂ) := by
    intro k
    induction k with
    | zero => exact ⟨by simp only [zpow_zero, neg_zero]; rfl, 1, by simp⟩
    | succ k ih =>
      obtain ⟨h1, ν, h2⟩ := ih
      refine ⟨by rw [_root_.zpow_add_one, deg_mul, h1, hΦ]; ring, μ * ν, ?_⟩
      rw [_root_.zpow_add_one, map_mul, ← Matrix.mulVec_mulVec, hcΦ, Matrix.mulVec_smul, h2, smul_smul]
    | pred k ih =>
      obtain ⟨h1, ν, h2⟩ := ih
      have h3 : deg Φ⁻¹ = 1 := by
        have h0 : deg (Φ⁻¹ * Φ) = 0 := by rw [inv_mul_cancel]; rfl
        rw [deg_mul] at h0; omega
      refine ⟨by rw [_root_.zpow_sub_one, deg_mul, h1, h3]; ring, μ⁻¹ * ν, ?_⟩
      rw [_root_.zpow_sub_one, map_mul, ← Matrix.mulVec_mulVec, hci, Matrix.mulVec_smul, h2, smul_smul]
  refine ⟨(c : Fin n → ℂ), hc0, fun w => ?_⟩
  obtain ⟨hd, ν, hν⟩ := pw (-deg w)
  have hz : deg ((Φ ^ (-deg w))⁻¹ * w) = 0 := by
    have h0 : deg ((Φ ^ (-deg w))⁻¹ * Φ ^ (-deg w)) = 0 := by rw [inv_mul_cancel]; rfl
    rw [deg_mul] at h0
    rw [deg_mul]; omega
  refine ⟨ν, ?_⟩
  have := (mem_inv U c).1 c.2 _ hz
  have e : w = Φ ^ (-deg w) * ((Φ ^ (-deg w))⁻¹ * w) := by group
  rw [e, map_mul, ← Matrix.mulVec_mulVec, this, hν]

theorem detOn_bot {A : Mat n} {S : Submodule ℂ (Fin n → ℂ)} (h : S = ⊥) : detOn A S = 1 := by
  subst h
  have hs : ∀ a ∈ (⊥ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊥ : Submodule ℂ (Fin n → ℂ)) := by
    intro a ha; rw [Submodule.mem_bot] at ha ⊢; subst ha; simp
  rw [detOn, dif_pos hs]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem inverseLFactor_eq_one_of_inv_eq_bot (U : WD x n) (Φ : x.W) (h : U.inv = ⊥) (s : ℂ) : U.WeilDeligneLFactorInv Φ s = 1 :=
  detOn_bot (by rw [WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq])

theorem tensor_inv_eq_bot_of_irreducible_of_lt {V : WD x n} {W : WD x m} {U : WD x l} (hV : V.Irr) (hm : m < n) (h : V.IsTensorProductWD W U)
    (Φ : x.W) (hΦ : deg Φ = -1) : U.inv = ⊥ := by
  by_contra hne
  obtain ⟨c, hc0, hc⟩ := line_of_inv U Φ hΦ hne
  obtain ⟨hl, t, hs, ht⟩ := h
  let T : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] Fin l → ℂ :=
    { toFun := fun X => ∑ i, ∑ j, X i j • t (Pi.single i 1) (Pi.single j 1)
      map_add' := fun X Y => by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a X => by simp [Matrix.smul_apply, Finset.smul_sum, smul_smul] }
  have hT : ∀ a b, T (Matrix.vecMulVec a b) = t a b := by
    intro a b
    show ∑ i, ∑ j, (a i * b j) • t (Pi.single i 1) (Pi.single j 1) = t a b
    conv_rhs => rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have sur : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, hT a b⟩
  have inj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_matrix, hl])).2 sur
  have eqv : ∀ w X, U.ρ w *ᵥ T X = T (V.ρ w * X * (W.ρ w)ᵀ) := by
    intro w X
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q hp hq => simp [Matrix.mulVec_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
    | h_std_basis i j a =>
      have e : Matrix.single i j a = Matrix.vecMulVec (Pi.single i a) (Pi.single j 1) := by
        ext p q; by_cases h1 : i = p <;> by_cases h2 : j = q <;> simp [Matrix.vecMulVec_apply, Matrix.single, h1, h2, eq_comm]
      rw [e, hT, (ht _ _).2 w, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hT]
  obtain ⟨X, rfl⟩ := sur c
  have hX : X ≠ 0 := fun e => hc0 (by simp [e])
  have st : ∀ w, ∀ a ∈ LinearMap.range X.mulVecLin, V.ρ w *ᵥ a ∈ LinearMap.range X.mulVecLin := by
    rintro w _ ⟨b, rfl⟩
    obtain ⟨μ, hμ⟩ := hc w
    have e : V.ρ w * X * (W.ρ w)ᵀ = μ • X := inj (by rw [← eqv, hμ, map_smul])
    have hb : b = (W.ρ w)ᵀ *ᵥ ((W.ρ w⁻¹)ᵀ *ᵥ b) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, inv_mul_one, Matrix.transpose_one, Matrix.one_mulVec]
    refine ⟨μ • ((W.ρ w⁻¹)ᵀ *ᵥ b), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← e]
    conv_rhs => rw [hb]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rcases hV.2 _ st with h0 | h0
  · refine hX (Matrix.toLin'.injective ?_)
    rw [map_zero]
    exact LinearMap.range_eq_bot.1 h0
  · have h1 := LinearMap.finrank_range_le X.mulVecLin
    rw [h0, finrank_top] at h1
    simp at h1
    omega

theorem dual_inv {V : WD x n} {W : WD x m} {U Ud : WD x l} (hV : V.Irr) (hm : m < n) (h : V.IsTensorProductWD W U)
    (hd : U.IsDual Ud) (Φ : x.W) (hΦ : deg Φ = -1) : Ud.inv = ⊥ := by
  by_contra hne
  obtain ⟨c, hc0, hc⟩ := line_of_inv Ud Φ hΦ hne
  obtain ⟨B, -, hB⟩ := hd
  obtain ⟨-, t, hs, ht⟩ := h
  have hf0 : B.val *ᵥ c ≠ 0 := fun e => hc0 (by
    have := congrArg ((↑B⁻¹ : Matrix (Fin l) (Fin l) ℂ) *ᵥ ·) e
    simpa [Matrix.mulVec_mulVec] using this)
  let L : (Fin n → ℂ) →ₗ[ℂ] Fin m → ℂ :=
    { toFun := fun a j => (B.val *ᵥ c) ⬝ᵥ t a (Pi.single j 1)
      map_add' := fun a b => by ext j; simp [dotProduct_add]
      map_smul' := fun z a => by ext j; simp [dotProduct_smul] }
  have hL : ∀ a, L a = 0 → ∀ b, (B.val *ᵥ c) ⬝ᵥ t a b = 0 := by
    intro a ha b
    rw [pi_eq_sum_univ' b, map_sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, dotProduct_smul]
    have : (B.val *ᵥ c) ⬝ᵥ t a (Pi.single j 1) = 0 := congrFun ha j
    rw [this, smul_zero]
  have fw : ∀ w y, (B.val *ᵥ c) ⬝ᵥ y = 0 → (B.val *ᵥ c) ⬝ᵥ (U.ρ w *ᵥ y) = 0 := by
    intro w y hy
    obtain ⟨μ, hμ⟩ := hc w
    have e : (B.val *ᵥ c) = μ • ((U.ρ w)ᵀ *ᵥ (B.val *ᵥ c)) := by
      conv_lhs => rw [← hB w]
      rw [← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have h1 : μ * ((B.val *ᵥ c) ⬝ᵥ (U.ρ w *ᵥ y)) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← smul_eq_mul, ← smul_dotProduct, ← e, hy]
    refine (mul_eq_zero.1 h1).resolve_left fun h2 => hf0 ?_
    rw [e, h2, zero_smul]
  have st : ∀ w, ∀ a ∈ LinearMap.ker L, V.ρ w *ᵥ a ∈ LinearMap.ker L := by
    intro w a ha
    rw [LinearMap.mem_ker] at ha ⊢
    funext j
    show (B.val *ᵥ c) ⬝ᵥ t (V.ρ w *ᵥ a) (Pi.single j 1) = 0
    have hb : (Pi.single j 1 : Fin m → ℂ) = W.ρ w *ᵥ (W.ρ w⁻¹ *ᵥ Pi.single j 1) := by
      rw [Matrix.mulVec_mulVec, mul_inv_one, Matrix.one_mulVec]
    rw [hb, ← (ht _ _).2 w]
    exact fw w _ (hL a ha _)
  rcases hV.2 _ st with h0 | h0
  · have h1 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h0)
    simp at h1
    omega
  · apply hf0
    have : ∀ y ∈ Submodule.span ℂ {c | ∃ a b, c = t a b}, (B.val *ᵥ c) ⬝ᵥ y = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨a, b, rfl⟩ := hy; exact hL a (LinearMap.mem_ker.1 (h0 ▸ Submodule.mem_top)) b
      | zero => simp
      | add p q _ _ hp hq => rw [dotProduct_add, hp, hq, add_zero]
      | smul z p _ hp => rw [dotProduct_smul, hp, smul_zero]
    exact dotProduct_eq_zero_iff.1 fun y => this y (hs ▸ Submodule.mem_top)

end ArtinGaloisProofs.LocalConverseTensorDual
