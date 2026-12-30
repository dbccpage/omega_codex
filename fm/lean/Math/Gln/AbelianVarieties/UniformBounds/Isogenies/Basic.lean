import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.LatticeIsogenyBasics
open Matrix
open Fintype (card)

def CancelsPositiveMultiples (R : Type) [Ring R] : Prop := ∀ (δ : ℕ) (x y : R), 0 < δ → δ • x = δ • y → x = y

theorem cancelsPositiveMultiples_real : CancelsPositiveMultiples ℝ := fun δ x y hδ h => by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hδ.ne') h

theorem cn_Zh_of_ZH (hZ : CoherentResidueProperties) : CancelsPositiveMultiples ProfiniteIntegerRing := fun δ x y hδ h => by
  refine sub_eq_zero.mp (hZ.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [smul_sub, natCast_zsmul, natCast_zsmul, h, sub_self]

section alg
variable {κ ι : Type} {R : Type} [Ring R]

theorem matrix_eq_of_nsmul_eq_nsmul (hR : CancelsPositiveMultiples R) {X Y : Matrix κ ι R} {δ : ℕ} (hδ : 0 < δ) (h : δ • X = δ • Y) : X = Y := by
  ext i j; exact hR δ _ _ hδ (by simpa using congrFun (congrFun h i) j)

theorem intCastMatrix_nsmul (δ : ℕ) (a : Matrix κ ι ℤ) : zc R (δ • a) = δ • zc R a := by ext; simp

theorem intCastMatrix_one_eq_one [DecidableEq ι] : zc R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, one_apply]

theorem intCastMatrix_transpose (a : Matrix κ ι ℤ) : zc R aᵀ = (zc R a)ᵀ := rfl

theorem cast_inv [Fintype κ] [DecidableEq ι] {a : Matrix ι κ ℤ} {T : Matrix κ ι ℤ} {δ : ℕ} (h : a * T = δ • 1) :
    zc R a * zc R T = δ • 1 := by rw [← intCastMatrix_mul₃, h, intCastMatrix_nsmul, intCastMatrix_one_eq_one]

variable [Fintype ι] [Fintype κ]

theorem swap_hom (hR : CancelsPositiveMultiples R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (h2 : A * A' = δ • 1)
    (hc : A * J = J' * A) : A' * J' = J * A' := by
  refine matrix_eq_of_nsmul_eq_nsmul hR hδ ?_
  calc δ • (A' * J') = A' * J' * (A * A') := by rw [h2, Matrix.mul_smul, Matrix.mul_one]
    _ = A' * (A * J) * A' := by rw [hc]; simp only [Matrix.mul_assoc]
    _ = δ • (J * A') := by rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]

theorem sq_of (hR : CancelsPositiveMultiples R) {A : Matrix κ ι R} {A' : Matrix ι κ R} {J : Matrix ι ι R} {J' : Matrix κ κ R}
    {δ : ℕ} (hδ : 0 < δ) [DecidableEq ι] [DecidableEq κ] (h1 : A' * A = δ • 1) (hc : A * J = J' * A) (hJ : J' * J' = -1) :
    J * J = -1 := by
  refine matrix_eq_of_nsmul_eq_nsmul hR hδ ?_
  calc δ • (J * J) = A' * (A * J) * J := by
        rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    _ = A' * (J' * J') * A := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, hc]; simp only [Matrix.mul_assoc]
    _ = δ • (-1) := by rw [hJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h1, smul_neg]

theorem comp_hom {μ : Type} [Fintype μ] {A : Matrix κ ι R} {B : Matrix ι μ R} {J₁ : Matrix μ μ R}
    {J : Matrix ι ι R} {J' : Matrix κ κ R} (hB : B * J₁ = J * B) (hA : A * J = J' * A) :
    A * B * J₁ = J' * (A * B) := by
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

end alg

section int
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sq_comm {A B : Matrix ι ι ℤ} {δ : ℕ} (hδ : 0 < δ) (h : A * B = δ • 1) : B * A = δ • 1 := by
  have hd : A.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, zero_mul, ← Nat.cast_smul_eq_nsmul ℤ, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hδ.ne') this.symm
  have e1 : A.det • (B * A) = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
    calc A.det • (B * A) = (A.adjugate * A) * (B * A) := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = A.adjugate * (A * B) * A := by simp only [Matrix.mul_assoc]
      _ = A.det • (δ • (1 : Matrix ι ι ℤ)) := by
          rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, adjugate_mul, smul_comm]
  ext i j
  exact mul_left_cancel₀ hd (by simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun e1 i) j)

theorem rect_comm (hc : card ι = card κ) {T : Matrix κ ι ℤ} {a : Matrix ι κ ℤ} {δ : ℕ} (hδ : 0 < δ)
    (h : a * T = δ • 1) : T * a = δ • 1 := by
  let e := Fintype.equivOfCardEq hc
  have h1 : a.submatrix id e * T.submatrix e id = δ • 1 := by
    rw [submatrix_mul_equiv, h, submatrix_id_id]
  have h2 := sq_comm hδ h1
  rw [← submatrix_mul T a e id e Function.bijective_id] at h2
  ext i j
  have := congrFun (congrFun h2 (e.symm i)) (e.symm j)
  simpa [one_apply] using this

end int

section blocks
variable {ι κ : Type}

theorem intCastMatrix_fromBlocks_diagonal {R : Type} [Ring R] (A : Matrix ι ι ℤ) (D : Matrix κ κ ℤ) :
    zc R (fromBlocks A 0 0 D) = fromBlocks (zc R A) 0 0 (zc R D) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

theorem posDef_blocks₂ [Fintype ι] [Fintype κ] {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have key : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) = star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
      star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec]
  rw [key]
  by_cases ha : x ∘ Sum.inl = 0
  · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
      funext i; rcases i with i | i
      exacts [congrFun ha i, congrFun hb i])
    rw [ha]; simpa using hD.dotProduct_mulVec_pos hb
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos ha) (hD.posSemidef.dotProduct_mulVec_nonneg _)

end blocks

section sys
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mem_hom {L : Sys Γ ι} {L' : Sys Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ zc ℝ a * L.j = L'.j * zc ℝ a ∧ ∀ s ∈ Δ, zc ProfiniteIntegerRing a * L.ρ s = L'.ρ s * zc ProfiniteIntegerRing a :=
  Iff.rfl

theorem sum_j (L : Sys Γ ι) (L' : Sys Γ κ) : (L.sum L').j = fromBlocks L.j 0 0 L'.j := rfl
theorem sum_ρ (L : Sys Γ ι) (L' : Sys Γ κ) (s : Γ) : (L.sum L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl

theorem sat (hZ : CoherentResidueProperties) (L : Sys Γ ι) (L' : Sys Γ κ) (Δ : Subgroup Γ) : Sat (Hom L L' Δ) := by
  unfold Sat
  intro m a hm ha
  rw [mem_hom] at ha ⊢
  simp only [intCastMatrix_nsmul, Matrix.smul_mul, Matrix.mul_smul] at ha
  exact ⟨matrix_eq_of_nsmul_eq_nsmul cancelsPositiveMultiples_real hm ha.1, fun s hs => matrix_eq_of_nsmul_eq_nsmul (cn_Zh_of_ZH hZ) hm (ha.2 s hs)⟩

theorem isog_refl (L : Sys Γ ι) : Isog L L := by
  unfold Isog Inj
  exact ⟨rfl, 1, mem_hom.2 ⟨by rw [intCastMatrix_one_eq_one, Matrix.one_mul, Matrix.mul_one],
    fun s _ => by rw [intCastMatrix_one_eq_one, Matrix.one_mul, Matrix.mul_one]⟩, 1, one_pos, 1, by simp⟩

theorem isog_symm (hZ : CoherentResidueProperties) {L : Sys Γ ι} {L' : Sys Γ κ} (h : Isog L L') : Isog L' L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  have hb := rect_comm hc hδ ha
  rw [mem_hom] at hT
  unfold Isog Inj
  exact ⟨hc.symm, a, mem_hom.2 ⟨swap_hom cancelsPositiveMultiples_real hδ (cast_inv ha) (cast_inv hb) hT.1,
    fun s _ => swap_hom (cn_Zh_of_ZH hZ) hδ (cast_inv ha) (cast_inv hb) (hT.2 s (Subgroup.mem_top s))⟩,
    δ, hδ, T, hb⟩

theorem isog_trans {L₁ L : Sys Γ ι} {L' : Sys Γ κ} (h₁ : Isog L₁ L) (h : Isog L L') : Isog L₁ L' := by
  obtain ⟨_, T₁, hT₁, δ₁, hδ₁, a₁, ha₁⟩ := h₁
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  rw [mem_hom] at hT₁ hT
  unfold Isog Inj
  refine ⟨hc, T * T₁, mem_hom.2 ⟨?_, fun s hs => ?_⟩, δ * δ₁, Nat.mul_pos hδ hδ₁, a₁ * a, ?_⟩
  · rw [intCastMatrix_mul₃]; exact comp_hom hT₁.1 hT.1
  · rw [intCastMatrix_mul₃]; exact comp_hom (hT₁.2 s hs) (hT.2 s hs)
  · calc a₁ * a * (T * T₁) = a₁ * (a * T) * T₁ := by simp only [Matrix.mul_assoc]
      _ = (δ * δ₁) • 1 := by
        rw [ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ha₁, mul_smul]

theorem pol_back {L : Sys Γ ι} {L' : Sys Γ κ} (h : Isog L L') (χ : Γ → ProfiniteIntegerRing) (hp : Pol χ L') :
    Pol χ L := by
  obtain ⟨hc, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨E', hj, ⟨hE1, hE2⟩, hE3⟩ := hp
  rw [mem_hom] at hT
  unfold Pol Inv Riemann
  refine ⟨Tᵀ * E' * T, sq_of cancelsPositiveMultiples_real hδ (cast_inv ha) hT.1 hj, ⟨?_, ?_⟩, fun s => ?_⟩
  · simp [transpose_mul, hE1, Matrix.mul_assoc]
  · have hj2 : L.jᵀ * (zc ℝ T)ᵀ = (zc ℝ T)ᵀ * L'.jᵀ := by
      rw [← transpose_mul, ← transpose_mul, hT.1]
    have e : L.jᵀ * zc ℝ (Tᵀ * E' * T) = (zc ℝ T)ᴴ * (L'.jᵀ * zc ℝ E') * zc ℝ T := by
      calc L.jᵀ * zc ℝ (Tᵀ * E' * T) = L.jᵀ * (zc ℝ T)ᵀ * zc ℝ E' * zc ℝ T := by
            rw [intCastMatrix_mul₃, intCastMatrix_mul₃, intCastMatrix_transpose]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hj2, conjTranspose_eq_transpose_of_trivial]; simp only [Matrix.mul_assoc]
    have inj : Function.Injective (zc ℝ T).mulVec := by
      intro v w hvw
      have := congrArg (zc ℝ a *ᵥ ·) hvw
      simp only [mulVec_mulVec, cast_inv ha, smul_mulVec, one_mulVec] at this
      exact funext fun i => cancelsPositiveMultiples_real δ _ _ hδ (by simpa using congrFun this i)
    rw [e]; exact hE2.conjTranspose_mul_mul_same inj
  · have h1 := hT.2 s (Subgroup.mem_top s)
    have h2 : (L.ρ s)ᵀ * (zc ProfiniteIntegerRing T)ᵀ = (zc ProfiniteIntegerRing T)ᵀ * (L'.ρ s)ᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    calc (L.ρ s)ᵀ * zc ProfiniteIntegerRing (Tᵀ * E' * T) * L.ρ s
        = (L.ρ s)ᵀ * (zc ProfiniteIntegerRing T)ᵀ * zc ProfiniteIntegerRing E' * (zc ProfiniteIntegerRing T * L.ρ s) := by
          rw [intCastMatrix_mul₃, intCastMatrix_mul₃, intCastMatrix_transpose]; simp only [Matrix.mul_assoc]
      _ = (zc ProfiniteIntegerRing T)ᵀ * ((L'.ρ s)ᵀ * zc ProfiniteIntegerRing E' * L'.ρ s) * zc ProfiniteIntegerRing T := by
          rw [h2, h1]; simp only [Matrix.mul_assoc]
      _ = χ s • zc ProfiniteIntegerRing (Tᵀ * E' * T) := by
          rw [hE3 s, Matrix.mul_smul, Matrix.smul_mul, intCastMatrix_mul₃, intCastMatrix_mul₃, intCastMatrix_transpose]

theorem isog_sum {L L₁ : Sys Γ ι} {L' L₁' : Sys Γ κ} (h : Isog L₁ L) (h' : Isog L₁' L') :
    Isog (L₁.sum L₁') (L.sum L') := by
  obtain ⟨_, T, hT, δ, hδ, a, ha⟩ := h
  obtain ⟨_, T', hT', δ', hδ', a', ha'⟩ := h'
  rw [mem_hom] at hT hT'
  unfold Isog Inj
  refine ⟨rfl, fromBlocks T 0 0 T', mem_hom.2 ⟨?_, fun s hs => ?_⟩, δ * δ', Nat.mul_pos hδ hδ',
    fromBlocks (δ' • a) 0 0 (δ • a'), ?_⟩
  · rw [intCastMatrix_fromBlocks_diagonal, sum_j, sum_j, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.1, hT'.1]
  · rw [intCastMatrix_fromBlocks_diagonal, sum_ρ, sum_ρ, fromBlocks_multiply, fromBlocks_multiply]; simp [hT.2 s hs, hT'.2 s hs]
  · have e1 : δ' • a * T = (δ * δ') • (1 : Matrix ι ι ℤ) := by
      rw [Matrix.smul_mul, ha, smul_smul, Nat.mul_comm]
    have e2 : δ • a' * T' = (δ * δ') • (1 : Matrix κ κ ℤ) := by rw [Matrix.smul_mul, ha', smul_smul]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, e1, e2]
    rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero]

theorem inv_sum {L : Sys Γ ι} {L' : Sys Γ κ} (χ : Γ → ProfiniteIntegerRing) (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ)
    (h : Inv χ L E) (h' : Inv χ L' E') : Inv χ (L.sum L') (fromBlocks E 0 0 E') := by
  obtain ⟨hj, ⟨hE1, hE2⟩, hE3⟩ := h
  obtain ⟨hj', ⟨hE1', hE2'⟩, hE3'⟩ := h'
  unfold Inv Riemann
  refine ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [sum_j, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [hj, hj']
  · rw [fromBlocks_transpose, hE1, hE1', fromBlocks_neg]; simp
  · have e : (fromBlocks L.j 0 0 L'.j)ᵀ * (fromBlocks E 0 0 E').map (Int.cast : ℤ → ℝ) =
        fromBlocks (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) 0 0 (L'.jᵀ * E'.map (Int.cast : ℤ → ℝ)) := by
      rw [fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]; simp
    rw [sum_j, e]; exact posDef_blocks₂ hE2 hE2'
  · rw [sum_ρ, intCastMatrix_fromBlocks_diagonal, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_smul]
    simp [hE3 s, hE3' s]

end sys
end AbelianUniformBounds.P.LatticeIsogenyBasics

open AbelianUniformBounds.P.LatticeIsogenyBasics in
theorem AbelianUniformBounds.P.is1 (hZH : AbelianUniformBounds.CoherentResidueProperties) : AbelianUniformBounds.IS1 := by
  unfold AbelianUniformBounds.IS1 AbelianUniformBounds.Two
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨fun Δ => sat hZH L L' Δ, isog_refl L,
    fun h => ⟨isog_symm hZH h, fun L₁ h₁ => isog_trans h₁ h, fun χ hp => pol_back h χ hp⟩,
    fun L₁ L₁' h₁ h₁' => isog_sum h₁ h₁', fun χ E E' hE hE' => inv_sum χ E E' hE hE'⟩
