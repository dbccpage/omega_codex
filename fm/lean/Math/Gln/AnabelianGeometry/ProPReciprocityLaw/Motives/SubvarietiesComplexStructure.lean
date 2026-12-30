import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Subvarieties
open Matrix Complex Family

variable {g g' g'' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
  {Ω'' : Matrix (Fin g'') (Fin g'') ℂ} {l m n : Type}

section ring
variable (R : Type) [CommRing R]

theorem riemannForm_transpose : (riemannForm R g)ᵀ = -riemannForm R g := by
  have : (fromBlocks 0 1 (-1) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)ᵀ =
      -fromBlocks 0 1 (-1) 0 := by simp [fromBlocks_transpose, fromBlocks_neg]
  rw [riemannForm, transpose_reindex, this]
  rfl

theorem reindex_neg_one : reindex finSumFinEquiv finSumFinEquiv (fromBlocks (-1) 0 0 (-1)) =
    (-1 : Matrix (Fin (g + g)) (Fin (g + g)) R) := by
  rw [← neg_zero, ← fromBlocks_neg]
  simp [submatrix_neg]

theorem riemannForm_mul_self : riemannForm R g * riemannForm R g = -1 := by
  simp [← reindex_neg_one, riemannForm, fromBlocks_multiply]

theorem riemannForm_map : (riemannForm ℤ g).map Int.cast = riemannForm R g := by
  simp [riemannForm, ← submatrix_map, fromBlocks_map, Matrix.map_neg]

variable {R}

theorem intCast_mul [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem intCast_smul (c : ℤ) (A : Matrix m n ℤ) :
    (c • A).map (Int.cast : ℤ → R) = (c : R) • A.map (Int.cast : ℤ → R) := by
  ext
  simp

end ring

theorem map_ofReal_mul [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)

theorem periods_eq : periods Ω = (fromCols Ω 1).submatrix id finSumFinEquiv.symm := by
  ext i j
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
    simp [periods, one_apply, Pi.single_apply, eq_comm, -Fin.natAdd_eq_addNat]

def complexStructure (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin (g + g)) (Fin (g + g)) ℝ :=
  letI X := Ω.map re
  letI Y := Ω.map im
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Y⁻¹ * X) Y⁻¹ (-Y - X * Y⁻¹ * X) (-(X * Y⁻¹)))

theorem mul_complexStructure_iff (hΩ : IsPeriodMatrix Ω) {N : Matrix n (Fin (g + g)) ℂ} :
    N * (complexStructure Ω).map ofReal = I • N ↔ ∃ A : Matrix n (Fin g) ℂ, N = A * periods Ω := by
  have unit := hΩ.2.det_pos.ne'.isUnit
  obtain ⟨X, Y, Z, hYZ, hXY, hJ⟩ : ∃ X Y Z : Matrix (Fin g) (Fin g) ℂ, Y * Z = 1 ∧ Ω = X + I • Y ∧
      (complexStructure Ω).map ofReal =
        reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Z * X) Z (-Y - X * Z * X) (-(X * Z))) := by
    refine ⟨(Ω.map re).map ofReal, (Ω.map im).map ofReal, (Ω.map im)⁻¹.map ofReal, ?_, ?_, ?_⟩
    · rw [← map_ofReal_mul, mul_nonsing_inv _ unit]
      simp
    · ext
      simp [mul_comm I]
    · simp [complexStructure, ← submatrix_map, fromBlocks_map, map_ofReal_mul, Matrix.map_neg,
        Matrix.map_sub]
  rw [hJ, periods_eq, reindex_apply]
  constructor
  · obtain ⟨N, rfl⟩ := (reindex (.refl n) finSumFinEquiv).surjective N
    rw [← fromCols_toCols N, reindex_apply, submatrix_mul_equiv, fromCols_mul_fromBlocks]
    refine fun h => ⟨N.toCols₂, ?_⟩
    have h₂ : N.toCols₁ * Z + N.toCols₂ * -(X * Z) = I • N.toCols₂ := by
      ext i j
      have := congr($h i (finSumFinEquiv (.inr j)))
      simp only [submatrix_apply, Matrix.smul_apply, Equiv.symm_apply_apply] at this
      exact this
    have : N.toCols₁ = N.toCols₂ * Ω := by
      rw [hXY, Matrix.mul_add, Matrix.mul_smul, ← Matrix.smul_mul, ← h₂]
      simp [Matrix.add_mul, Matrix.mul_assoc, mul_eq_one_comm.1 hYZ]
    change _ = (N.toCols₂ * fromCols Ω 1).submatrix id _
    rw [mul_fromCols, this, Matrix.mul_one]
    rfl
  · rintro ⟨A, rfl⟩
    have h₁ : Ω * (Z * X) + 1 * (-Y - X * Z * X) = I • Ω := by
      simp [hXY, add_mul, ← mul_assoc, hYZ, smul_smul]
      abel
    have h₂ : Ω * Z + 1 * -(X * Z) = I • 1 := by simp [hXY, add_mul, hYZ]
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, submatrix_mul_equiv, fromCols_mul_fromBlocks, h₁, h₂,
      show fromCols (I • Ω) (I • (1 : Matrix (Fin g) (Fin g) ℂ)) = I • fromCols Ω 1 by
        ext i (j | j) <;> rfl]
    rfl

theorem periods_mul_complexStructure (hΩ : IsPeriodMatrix Ω) :
    periods Ω * (complexStructure Ω).map ofReal = I • periods Ω :=
  (mul_complexStructure_iff hΩ).2 ⟨1, (Matrix.one_mul _).symm⟩

theorem periods_mul_inj (hΩ : IsPeriodMatrix Ω) {M N : Matrix (Fin (g + g)) n ℝ} :
    periods Ω * M.map ofReal = periods Ω * N.map ofReal ↔ M = N := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  ext i j
  have key (a) := congr($h a j)
  simp only [mul_apply, Fin.sum_univ_add, periods, of_apply, Fin.append_left, Fin.append_right,
    Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    map_apply] at key
  have first : ∀ a, M (Fin.castAdd g a) j = N (Fin.castAdd g a) j :=
    congrFun <| mulVec_injective_of_isUnit hΩ.2.isUnit <| funext fun a => by
      simpa [mulVec, dotProduct] using congrArg im (key a)
  induction i using Fin.addCases with
  | left a => exact first a
  | right a => simpa [first] using key a

theorem isHom_iff (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω')
    {φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ} : IsHom Ω Ω' φ ↔
    φ.map (Int.cast : ℤ → ℝ) * complexStructure Ω = complexStructure Ω' * φ.map (Int.cast : ℤ → ℝ) := by
  rw [IsHom, ← mul_complexStructure_iff hΩ, ← periods_mul_inj hΩ', map_ofReal_mul, map_ofReal_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, periods_mul_complexStructure hΩ', Matrix.smul_mul]
  rfl

theorem complexStructure_mul_self (hΩ : IsPeriodMatrix Ω) :
    complexStructure Ω * complexStructure Ω = -1 := by
  simp [← periods_mul_inj hΩ, map_ofReal_mul, ← Matrix.mul_assoc, periods_mul_complexStructure hΩ,
    smul_smul, Matrix.map_neg]

theorem complexStructure_injOn : Set.InjOn complexStructure {Ω | IsPeriodMatrix (g := g) Ω} := by
  intro Ω hΩ Ω' hΩ' h
  obtain ⟨hX, hY, -⟩ := fromBlocks_inj.1 ((reindex _ _).injective h)
  rw [← hY] at hX
  have hX := hΩ.2.inv.isUnit.mul_left_cancel hX
  have hY := Matrix.inv_inj hY hΩ.2.det_pos.ne'.isUnit
  exact Matrix.ext fun i j => Complex.ext congr($hX i j) congr($hY i j)

theorem neg_riemannForm_mul (A B C D : Matrix (Fin g) (Fin g) ℝ) :
    -riemannForm ℝ g * reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C D) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (-C) (-D) A B) := by
  rw [← riemannForm_transpose]
  simp [riemannForm, fromBlocks_transpose, fromBlocks_multiply]

theorem posDef_riemannForm_mul (hΩ : IsPeriodMatrix Ω) :
    (-riemannForm ℝ g * complexStructure Ω).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit ?_).2 (.mul
    (.of_mul_eq_one (riemannForm ℝ g) (by simp [riemannForm_mul_self]))
    (.of_mul_eq_one (-complexStructure Ω) (by simp [complexStructure_mul_self hΩ])))
  have symm : (Ω.map im)⁻¹ * Ω.map re = (Ω.map re * (Ω.map im)⁻¹)ᴴ := by
    simp [transpose_nonsing_inv, (hΩ.1.map re).eq, (hΩ.1.map im).eq]
  let _ := hΩ.2.isUnit.invertible
  rw [complexStructure, neg_riemannForm_mul, neg_neg, symm]
  refine ((hΩ.2.inv.fromBlocks₂₂ _ _).2 ?_).submatrix _
  rw [← symm]
  simpa [mul_assoc] using hΩ.2.posSemidef

theorem exists_complexStructure_eq {J : Matrix (Fin (g + g)) (Fin (g + g)) ℝ} (hJ : J * J = -1)
    (pos : (-riemannForm ℝ g * J).PosDef) :
    ∃ Ω : Matrix (Fin g) (Fin g) ℂ, IsPeriodMatrix Ω ∧ complexStructure Ω = J := by
  obtain ⟨J, rfl⟩ := (reindex finSumFinEquiv finSumFinEquiv).surjective J
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, fromBlocks A B C D = J := ⟨_, _, _, _, fromBlocks_toBlocks J⟩
  rw [neg_riemannForm_mul] at pos
  replace pos : (fromBlocks (-C) (-D) A B).PosDef := by
    simpa using pos.submatrix finSumFinEquiv.injective
  have hB : B.PosDef := pos.submatrix Sum.inr_injective
  have hA : Aᵀ = -D := (isHermitian_fromBlocks_iff.1 pos.1).2.2.1
  rw [← reindex_neg_one, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply] at hJ
  obtain ⟨hC, hD, -⟩ := fromBlocks_inj.1 ((reindex _ _).injective hJ)
  let _ := hB.isUnit.invertible
  have hD : B⁻¹ * A * B = -D := by simp [mul_assoc, eq_neg_of_add_eq_zero_left hD]
  have hY : B⁻¹.IsSymm := hB.inv.1
  have hX : (B⁻¹ * A).IsSymm := by rw [Matrix.IsSymm, transpose_mul, hA, ← hD, hY.eq]; simp
  obtain ⟨Ω, symm, hre, him⟩ : ∃ Ω : Matrix (Fin g) (Fin g) ℂ,
      Ω.IsSymm ∧ Ω.map re = B⁻¹ * A ∧ Ω.map im = B⁻¹ :=
    ⟨of fun i j => ⟨(B⁻¹ * A) i j, B⁻¹ i j⟩,
      .ext fun i j => Complex.ext (hX.apply i j) (hY.apply i j), rfl, rfl⟩
  refine ⟨Ω, ⟨symm, him ▸ hB.inv⟩, congrArg _ (fromBlocks_inj.2 ?_)⟩
  rw [hre, him, inv_inv_of_invertible]
  exact ⟨by simp, rfl, by simp [mul_assoc, eq_sub_of_add_eq hC, mul_sub], by simp [hD]⟩

variable {φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ}

theorem isHom_mul {ψ : Matrix (Fin (g'' + g'')) (Fin (g' + g')) ℤ} (hψ : IsHom Ω' Ω'' ψ)
    (hφ : IsHom Ω Ω' φ) : IsHom Ω Ω'' (ψ * φ) := by
  obtain ⟨A, hA⟩ := hψ
  obtain ⟨B, hB⟩ := hφ
  exact ⟨A * B, by rw [intCast_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]⟩

theorem isHom_smul (hφ : IsHom Ω Ω' φ) (c : ℤ) : IsHom Ω Ω' (c • φ) :=
  let ⟨A, hA⟩ := hφ
  ⟨(c : ℂ) • A, by rw [intCast_smul, Matrix.mul_smul, hA, Matrix.smul_mul]⟩

theorem isHom_aeval (hΩ : IsPeriodMatrix Ω) {φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ}
    (hφ : IsHom Ω Ω φ) (f : Polynomial ℤ) : IsHom Ω Ω (f.aeval φ) := by
  rw [isHom_iff hΩ hΩ] at hφ ⊢
  change Commute ((Algebra.ofId ℤ ℝ).mapMatrix _) _ at hφ ⊢
  rw [← Polynomial.aeval_algHom_apply]
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (Polynomial.aeval_mem_adjoin_singleton ℤ _) hφ.symm).symm

theorem isHom_adjoint (hΩ : IsPeriodMatrix Ω) (hΩ' : IsPeriodMatrix Ω') (hφ : IsHom Ω Ω' φ) :
    IsHom Ω' Ω ((riemannForm ℤ g)ᵀ * φᵀ * riemannForm ℤ g') := by
  have adjoint {g} {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : IsPeriodMatrix Ω) :
      (complexStructure Ω)ᵀ = riemannForm ℝ g * complexStructure Ω * riemannForm ℝ g := by
    simpa [riemannForm_transpose, mul_assoc, riemannForm_mul_self] using
      congr($((posDef_riemannForm_mul hΩ).1.eq) * riemannForm ℝ g)
  have cancel (M : Matrix (Fin (g + g)) (Fin (g' + g')) ℝ) :
      riemannForm ℝ g * (riemannForm ℝ g * M) = -M := by
    simp [← Matrix.mul_assoc, riemannForm_mul_self]
  have := congr(riemannForm ℝ g * $((isHom_iff hΩ hΩ').1 hφ)ᵀ * riemannForm ℝ g')
  rw [isHom_iff hΩ' hΩ]
  simp only [intCast_mul, transpose_map, riemannForm_map]
  simpa [adjoint hΩ, adjoint hΩ', Matrix.mul_assoc, cancel, riemannForm_mul_self,
    riemannForm_transpose] using this.symm

end MainClauses.AnabelianReciprocity.ProP.Motives.Subvarieties
