import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure
import Gln.AnabelianGeometry.TeichmullerForms.Prym.AlternatingForms

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Matrix Family

variable {g g' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {m n : Type}
  [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

attribute [-simp] zsmul_eq_mul zsmul_one

namespace Subvarieties

theorem exists_eq_pullback_riemannForm {E : Matrix n n ℤ} (hE : Eᵀ = -E) :
    ∃ (h : ℕ) (C : Matrix (Fin (h + h)) n ℤ) (B : Matrix n (Fin (h + h)) ℤ) (c : ℤ),
      c ≠ 0 ∧ C * B = c • 1 ∧ E = Cᵀ * riemannForm ℤ h * C := by
  have alt : E.toBilin'.IsAlt := fun y => by
    have := dotProduct_mulVec y E y
    rw [← mulVec_transpose, hE, neg_mulVec, neg_dotProduct, dotProduct_comm (E *ᵥ y)] at this
    rw [toBilin'_apply']
    omega
  obtain ⟨h, d, α, β, hd, sum, -, onto⟩ := Forms.Prym.AlternatingForms.exists_coordinates alt
  let C : Matrix (Fin h ⊕ Fin h) n ℤ := LinearMap.toMatrix' (.pi (Sum.elim (d • α) β))
  have (x : Fin h ⊕ Fin h → ℤ) : ∃ y, C *ᵥ y = (∏ i, d i) • x := by
    choose e he using fun i => Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    refine (onto (e * x ∘ .inl) ((∏ i, d i) • x ∘ .inr)).imp fun y hy => ?_
    ext (i | i) <;> simp [C, hy, he i, mul_assoc]
  choose B hB using this
  refine ⟨h, C.submatrix finSumFinEquiv.symm id, of fun i j => B (Pi.single (finSumFinEquiv.symm j) 1) i,
    ∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => hd i, ?_, ?_⟩
  · ext i j
    refine (congrFun (hB _) _).trans ?_
    simp only [Pi.smul_apply, Matrix.smul_apply, one_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]
  · rw [riemannForm, transpose_submatrix, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv]
    ext i j
    rw [← toBilin'_single E, sum]
    simp [mul_apply, C, one_apply, mul_sub, neg_add_eq_sub, mul_assoc, mul_left_comm]

omit [DecidableEq n] in
theorem exists_generalisedInverse (ψ : Matrix m n ℤ) :
    ∃ (G : Matrix n m ℤ) (d : ℤ), 0 < d ∧ ψ * G * ψ = d • ψ := by
  let f := (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨G, rfl⟩ := s.exists_extend
  have hG : ψ.map (Int.cast : ℤ → ℚ) * G.toMatrix' * ψ.map (Int.cast : ℤ → ℚ) = ψ.map Int.cast :=
    ext_iff_mulVec.2 fun x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      exact congr(($hs (f.rangeRestrict x)).1)
  generalize G.toMatrix' = G at hG
  refine ⟨G.num, G.den, Int.natCast_pos.2 G.den_ne_zero.pos, map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  simp only [intCast_mul, intCast_smul]
  rw [(inv_smul_eq_iff₀ (Nat.cast_ne_zero.2 G.den_ne_zero)).1 G.inv_denom_smul_num, Matrix.mul_smul,
    Matrix.smul_mul, hG, Int.cast_natCast]

theorem exists_leftInverse {i : Matrix m n ℤ} (inj : i.mulVec.Injective) :
    ∃ (G : Matrix n m ℤ) (d : ℤ), 0 < d ∧ G * i = d • 1 :=
  let ⟨G, d, hd, hG⟩ := exists_generalisedInverse i
  ⟨G, d, hd, ext_iff_mulVec.2 fun x => inj <| by simp [← Matrix.mul_assoc, hG]⟩

omit [DecidableEq m] [DecidableEq n] in
theorem mul_eq_zero_of_orthogonal (hΩ : IsPeriodMatrix Ω) {M : Matrix (Fin (g + g)) n ℝ}
    {N : Matrix n n ℝ} (hM : complexStructure Ω * M = M * N) {X : Matrix n m ℝ}
    (hX : Mᵀ * riemannForm ℝ g * M * X = 0) : M * X = 0 := by
  have pos := posDef_riemannForm_mul hΩ
  have : Mᵀ * ((-riemannForm ℝ g * complexStructure Ω) * (M * X)) = 0 := by
    rw [← pos.1.eq, conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc, hM]
    simpa [Matrix.mul_assoc, riemannForm_transpose] using congr(Nᵀ * $hX)
  refine ext_iff_mulVec.2 fun x => ?_
  rw [zero_mulVec]
  by_contra h
  refine (pos.dotProduct_mulVec_pos h).ne' ?_
  rw [star_trivial, mulVec_mulVec, ← mulVec_mulVec x M, ← vecMul_transpose M, ← dotProduct_mulVec,
    mulVec_mulVec, this]
  simp

end Subvarieties
open Subvarieties

theorem exists_subvariety (hΩ : IsPeriodMatrix Ω) (M : Matrix (Fin (g + g)) n ℤ) {N : Matrix n n ℝ}
    (hM : complexStructure Ω * M.map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N) :
    ∃ (h : ℕ) (τ : Matrix (Fin h) (Fin h) ℂ) (B : Matrix n (Fin (h + h)) ℤ)
      (q : Matrix (Fin (h + h)) (Fin (g + g)) ℤ) (c : ℤ), IsPeriodMatrix τ ∧ IsHom τ Ω (M * B) ∧
      IsHom Ω τ q ∧ 0 < c ∧ q * (M * B) = c • 1 ∧ M * B * q * M = c • M := by
  obtain ⟨h, C, B, c, hc, hCB, hE⟩ := exists_eq_pullback_riemannForm (E := Mᵀ * riemannForm ℤ g * M)
    (by simp [riemannForm_transpose, Matrix.mul_assoc])
  have hC : M * B * C = c • M := by
    have : Mᵀ * riemannForm ℤ g * M * (B * C - c • 1) = 0 := by
      rw [hE, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc C, hCB]
      simp
    have : M * (B * C - c • 1) = 0 := map_injective (Int.cast_injective (α := ℝ)) <| by
      simp only [intCast_mul, Matrix.map_zero _ Int.cast_zero]
      refine mul_eq_zero_of_orthogonal hΩ hM ?_
      simpa only [intCast_mul, Matrix.map_zero _ Int.cast_zero, transpose_map, riemannForm_map] using
        congr(($this).map (Int.cast : ℤ → ℝ))
    simpa [Matrix.mul_sub, sub_eq_zero, Matrix.mul_assoc] using this
  have form : (M * B)ᵀ * riemannForm ℤ g * (M * B) = (c * c) • riemannForm ℤ h := calc
    _ = (C * B)ᵀ * riemannForm ℤ h * (C * B) := by simpa [Matrix.mul_assoc] using congr(Bᵀ * $hE * B)
    _ = _ := by simp [hCB, smul_smul]
  let q := (riemannForm ℤ h)ᵀ * (M * B)ᵀ * riemannForm ℤ g
  have hq : q * (M * B) = (c * c) • 1 := by
    simpa [q, Matrix.mul_assoc, riemannForm_transpose, riemannForm_mul_self] using
      congr((riemannForm ℤ h)ᵀ * $form)
  suffices ∃ τ, IsPeriodMatrix τ ∧ IsHom τ Ω (M * B) by
    obtain ⟨τ, hτ, hom⟩ := this
    refine ⟨h, τ, B, q, c * c, hτ, hom, isHom_adjoint hτ hΩ hom, mul_self_pos.2 hc, hq,
      (smul_right_inj hc).1 ?_⟩
    rw [← Matrix.mul_smul, smul_comm c, ← hC, Matrix.mul_assoc _ q, ← Matrix.mul_assoc q, hq]
    simp
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin (h + h)) (Fin (h + h)) ℝ,
      (M * B).map (Int.cast : ℤ → ℝ) * J = complexStructure Ω * (M * B).map (Int.cast : ℤ → ℝ) := by
    refine ⟨C.map (Int.cast : ℤ → ℝ) * (c : ℝ)⁻¹ • (N * B.map (Int.cast : ℤ → ℝ)), ?_⟩
    rw [← Matrix.mul_assoc, ← intCast_mul, hC, intCast_smul, intCast_mul]
    simp [← Matrix.mul_assoc, hM, hc]
  clear_value q
  generalize M * B = i at form hq hJ
  have inj : (i.map (Int.cast : ℤ → ℝ)).mulVec.Injective := fun x y e => by
    have := congr(q.map (Int.cast : ℤ → ℝ) *ᵥ $e)
    simp only [mulVec_mulVec, ← intCast_mul, hq, intCast_smul] at this
    simpa [smul_mulVec, hc] using this
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ, IsPeriodMatrix τ ∧ complexStructure τ = J := by
    refine exists_complexStructure_eq (ext_iff_mulVec.2 fun x => inj ?_) ?_
    · rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, hJ, Matrix.mul_assoc, hJ, ← Matrix.mul_assoc,
        complexStructure_mul_self hΩ]
      simp
    have pos : (0 : ℝ) < (c * c : ℤ) := Int.cast_pos.2 (mul_self_pos.2 hc)
    have := congr(($form).map (Int.cast : ℤ → ℝ))
    simp only [intCast_mul, intCast_smul, riemannForm_map, transpose_map] at this
    convert ((posDef_riemannForm_mul hΩ).conjTranspose_mul_mul_same inj).smul (inv_pos.2 pos) using 1
    rw [← (inv_smul_eq_iff₀ pos.ne').2 this]
    simp [Matrix.mul_assoc, hJ]
  exact ⟨τ, hτ, (isHom_iff hτ hΩ).2 hJ⟩

theorem exists_kernel (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω')
    {ψ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ} (hψ : IsHom Ω Ω' ψ) :
    ∃ (h : ℕ) (τ : Matrix (Fin h) (Fin h) ℂ) (i : Matrix (Fin (g + g)) (Fin (h + h)) ℤ)
      (q : Matrix (Fin (h + h)) (Fin (g + g)) ℤ) (r : Matrix (Fin (g + g)) (Fin (g' + g')) ℤ) (c : ℤ),
      IsPeriodMatrix τ ∧ IsHom τ Ω i ∧ IsHom Ω τ q ∧ 0 < c ∧ ψ * i = 0 ∧ q * i = c • 1 ∧
      i * q + r * ψ = c • 1 := by
  obtain ⟨G, d, hd, hG⟩ := exists_generalisedInverse ψ
  obtain ⟨M, hM⟩ : ∃ M, M + G * ψ = d • 1 := ⟨_, sub_add_cancel _ _⟩
  have zero : ψ * M = 0 := by
    simpa [Matrix.mul_add, ← Matrix.mul_assoc, hG] using congr(ψ * $hM)
  obtain ⟨h, τ, B, q, c, hτ, hi, hq, hc, left, right⟩ := exists_subvariety hΩ M
    (N := (d : ℝ)⁻¹ • (complexStructure Ω * M.map (Int.cast : ℤ → ℝ))) (by
      have := congr(($hM).map (Int.cast : ℤ → ℝ) * (complexStructure Ω * M.map (Int.cast : ℤ → ℝ)))
      rw [Matrix.map_add _ Int.cast_add, add_mul, intCast_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (ψ.map _), (isHom_iff hΩ hΩ').1 hψ, Matrix.mul_assoc, ← intCast_mul, zero,
        intCast_smul] at this
      rw [Matrix.mul_smul, eq_inv_smul_iff₀ (Int.cast_ne_zero.2 hd.ne')]
      simpa using this.symm)
  refine ⟨h, τ, M * B, d • q, c • G - M * B * q * G, d * c, hτ, hi, isHom_smul hq d, mul_pos hd hc,
    by simp [← Matrix.mul_assoc, zero], by rw [Matrix.smul_mul, left, smul_smul], ?_⟩
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc _ G, eq_sub_of_add_eq' hM, mul_sub, right]
  simp only [Matrix.mul_smul, mul_one]
  module

theorem eq_of_isHom {τ τ' : Matrix (Fin g') (Fin g') ℂ} {i : Matrix (Fin (g + g)) (Fin (g' + g')) ℤ}
    (hΩ : IsPeriodMatrix Ω) (hτ : IsPeriodMatrix τ) (hτ' : IsPeriodMatrix τ') (h : IsHom τ Ω i)
    (h' : IsHom τ' Ω i) (inj : i.mulVec.Injective) : τ = τ' := by
  obtain ⟨G, d, hd, left⟩ := exists_leftInverse inj
  have := congr(G.map (Int.cast : ℤ → ℝ) * $(((isHom_iff hτ hΩ).1 h).trans ((isHom_iff hτ' hΩ).1 h').symm))
  simp only [← Matrix.mul_assoc, ← intCast_mul, left, intCast_smul] at this
  exact complexStructure_injOn hτ hτ' (by simpa [hd.ne'] using this)

end MainClauses.AnabelianReciprocity.ProP.Motives
