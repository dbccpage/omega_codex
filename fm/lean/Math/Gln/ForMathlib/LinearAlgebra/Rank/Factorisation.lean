import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.LinearAlgebra.Spectrum.Eigenvalue
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
import Gln.ForMathlib.Polynomial.Multivariate.TotalDegree

namespace Matrix

variable {K m n r : Type*} [Field K] [Fintype m] [Fintype n] [Fintype r] {M : Matrix m n K}

omit [Fintype m] in
theorem exists_mul_eq_of_rank_le (hM : M.rank ≤ Fintype.card r) :
    ∃ (C : Matrix m r K) (D : Matrix r n K), C * D = M := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : LinearMap.range M.mulVecLin →ₗ[K] r → K, Function.Injective f :=
    finrank_le_iff_exists_linearMap.1 (hM.trans (Module.finrank_fintype_fun_eq_card K).ge)
  obtain ⟨g, hgf⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  refine ⟨(Submodule.subtype _ ∘ₗ g).toMatrix', (f ∘ₗ M.mulVecLin.rangeRestrict).toMatrix', ?_⟩
  rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ f g, hgf]
  exact LinearMap.toMatrix'_toLin' M

variable [DecidableEq r]

theorem isUnit_of_card_le_rank {G : Matrix r r K} (le : Fintype.card r ≤ G.rank) : IsUnit G := by
  rwa [← linearIndependent_col_iff_isUnit, linearIndependent_iff_card_le_finrank_span, Set.finrank,
    ← rank_eq_finrank_span_cols]

theorem mul_eq_smul_one_of_card_le_rank {C : Matrix m r K} {D : Matrix r m K} {a : K} (ne : a ≠ 0)
    (idem : C * D * (C * D) = a • (C * D)) (le : Fintype.card r ≤ (C * D).rank) :
      D * C = a • 1 := by
  have unit : IsUnit (D * C) := isUnit_of_card_le_rank <| calc
    _ ≤ (a • (C * D)).rank := by rwa [rank_smul_of_mem_nonZeroDivisors _ (by simpa)]
    _ = (C * (D * C) * D).rank := by simp only [← idem, Matrix.mul_assoc]
    _ ≤ (D * C).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact (unit.mul unit).mul_left_cancel (by simpa [Matrix.mul_assoc] using congr(D * $idem * C))

theorem exists_rank_factorization_of_idempotent {P : Matrix m m K} (idem : P * P = P)
    (rank_eq : P.rank = Fintype.card r) :
    ∃ (C : Matrix m r K) (D : Matrix r m K), D * C = 1 ∧ C * D = P := by
  obtain ⟨C, D, rfl⟩ := exists_mul_eq_of_rank_le (r := r) rank_eq.le
  exact ⟨C, D, by simpa using mul_eq_smul_one_of_card_le_rank one_ne_zero (by simpa) rank_eq.ge, rfl⟩

theorem exists_leftInverse_mul_eq_of_rank_eq {P : Matrix m m K} {B : Matrix m r K}
    (injective : Function.Injective B.mulVec) (mem : P * B = B)
    (rank_eq : P.rank = Fintype.card r) :
    ∃ C : Matrix r m K, C * B = 1 ∧ B * C = P := by
  obtain ⟨C, D, rfl⟩ := exists_mul_eq_of_rank_le (r := r) rank_eq.le
  obtain ⟨u, hu⟩ : IsUnit (D * B) := mulVec_injective_iff_isUnit.1 <| .of_comp (f := C.mulVec) <| by
    simpa [Function.comp_def, ← Matrix.mul_assoc, mem] using injective
  refine ⟨u⁻¹.1 * D, by rw [Matrix.mul_assoc, ← hu, u.inv_mul], ?_⟩
  calc B * (u⁻¹.1 * D) = C * (u.1 * u⁻¹.1) * D := by simp only [hu, ← Matrix.mul_assoc, mem]
    _ = C * D := by rw [u.mul_inv, Matrix.mul_one]

theorem exists_range_mulVecLin_eq {κ R : Type*} [Fintype κ] [DecidableEq κ]
    [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (L : Submodule R (κ → R)) :
    ∃ ψ : Matrix κ κ R, LinearMap.range ψ.mulVecLin = L := by
  obtain ⟨f⟩ : Nonempty (Fin (Module.finrank R L) ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using L.finrank_le)
  let g := (Module.finBasis R L).equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft R R f
  have surj : Function.Surjective g := (Module.finBasis R L).equivFun.symm.surjective.comp
    (LinearMap.funLeft_surjective_of_injective R R f f.injective)
  refine ⟨LinearMap.toMatrix' (L.subtype ∘ₗ g), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix',
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj), L.range_subtype]

end Matrix
