import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.CoefficientSystems.RegularFunctions
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open MvPolynomial

namespace ArtinGaloisProofs.rhogam

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def EmbeddingBasisMatrix (K : Type) [Field K] [NumberField K] : Matrix (K →+* ℂ) (Fin (Module.finrank ℚ K)) ℂ :=
  Matrix.of fun ι i => ι (Module.finBasis ℚ K i)

theorem lin_ind : LinearIndependent ℂ (fun ι : K →+* ℂ => (ι : K → ℂ)) := by
  have h := linearIndependent_monoidHom K ℂ
  have hinj : Function.Injective (fun ι : K →+* ℂ => (ι : K →* ℂ)) := fun a b hab =>
    RingHom.ext fun x => DFunLike.congr_fun hab x
  exact h.comp _ hinj

theorem vecMul_inj (c : (K →+* ℂ) → ℂ) (hc : Matrix.vecMul c (EmbeddingBasisMatrix K) = 0) : c = 0 := by
  set b := Module.finBasis ℚ K
  have hx : ∀ x : K, ∑ ι, c ι * ι x = 0 := by
    intro x
    have h1 : ∀ ι : K →+* ℂ, ι x = ∑ i, (b.repr x i : ℂ) * ι (b i) := by
      intro ι
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_rat_smul, Rat.smul_def]
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := congrFun hc i
    simp only [Matrix.vecMul, dotProduct, EmbeddingBasisMatrix, Matrix.of_apply, Pi.zero_apply] at h2
    calc ∑ ι, c ι * ((b.repr x i : ℂ) * ι (b i)) = (b.repr x i : ℂ) * ∑ ι, c ι * ι (b i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ι _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  have h3 := Fintype.linearIndependent_iff.1 (lin_ind (K := K)) c (by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hx x)
  funext ι; exact h3 ι

theorem embeddingBasisMatrix_mulVec_surjective : Function.Surjective (EmbeddingBasisMatrix K).mulVec := by
  have hinj : Function.Injective (Matrix.transpose (EmbeddingBasisMatrix K)).mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply vecMul_inj
    simpa [Matrix.mulVecLin_apply] using hc
  have h1 : (Matrix.transpose (EmbeddingBasisMatrix K)).rank = Fintype.card (K →+* ℂ) := by
    unfold Matrix.rank
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  rw [Matrix.rank_transpose] at h1
  have h2 : LinearMap.range (EmbeddingBasisMatrix K).mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, ← h1]
    rfl
  intro z
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 h2 z
  exact ⟨y, by simpa [Matrix.mulVecLin_apply] using hy⟩

theorem dens_mat (Q : MvPolynomial (MatrixCoordinateIndex K n) ℂ)
    (hQ : ∀ X : Matrix (Fin n) (Fin n) K, eval (fun x : MatrixCoordinateIndex K n => x.1 (X x.2.1 x.2.2)) Q = 0)
    (z : MatrixCoordinateIndex K n → ℂ) : eval z Q = 0 := by
  set b := Module.finBasis ℚ K
  let lin : MatrixCoordinateIndex K n → MvPolynomial (Fin (Module.finrank ℚ K) × Fin n × Fin n) ℂ :=
    fun x => ∑ i, C (EmbeddingBasisMatrix K x.1 i) * X (i, x.2.1, x.2.2)
  have hev : ∀ y x, eval y (lin x) = ∑ i, EmbeddingBasisMatrix K x.1 i * y (i, x.2.1, x.2.2) := by
    intro y x; simp [lin]
  have hb : ∀ y, eval y (bind₁ lin Q) = eval (fun x => eval y (lin x)) Q := by
    intro y; simp only [eval, eval₂Hom_bind₁]
  have hQ0 : bind₁ lin Q = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun y hy => ?_
    choose c hc using fun j => hy j (Set.mem_univ j)
    rw [map_zero, hb]
    have he : (fun x => eval y (lin x)) = fun x : MatrixCoordinateIndex K n => x.1 (∑ i, c (i, x.2.1, x.2.2) • b i) := by
      funext x
      rw [hev, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, nsmul_eq_mul, ← hc]
      simp [EmbeddingBasisMatrix, b, mul_comm]
    have h7 := hQ (Matrix.of fun a a' => ∑ i, c (i, a, a') • b i)
    simp only [Matrix.of_apply] at h7
    rw [he]; exact h7
  choose y hy using fun (p : Fin n × Fin n) => embeddingBasisMatrix_mulVec_surjective (K := K) (fun ι => z (ι, p.1, p.2))
  have hz : z = fun x => eval (fun j => y (j.2.1, j.2.2) j.1) (lin x) := by
    funext x
    rw [hev]
    have h4 := congrFun (hy (x.2.1, x.2.2)) x.1
    simp only [Matrix.mulVec, dotProduct] at h4
    rw [← h4]
  rw [hz, ← hb, hQ0, map_zero]

theorem dens (f : ((K →+* ℂ) → GL (Fin n) ℂ) → ℂ) (hf : IsRegularOnGLProduct f)
    (h0 : ∀ γ : GL (Fin n) K, f (fun ι => Matrix.GeneralLinearGroup.map ι γ) = 0)
    (k : (K →+* ℂ) → GL (Fin n) ℂ) : f k = 0 := by
  obtain ⟨P, m, hP⟩ := hf
  have hQ : ∀ X : Matrix (Fin n) (Fin n) K, eval (fun x : MatrixCoordinateIndex K n => x.1 (X x.2.1 x.2.2)) (P * DetProductPolynomial₂) = 0 := by
    intro X
    rw [map_mul, eval_Dp]
    by_cases hX : X.det = 0
    · obtain ⟨ι0⟩ := (inferInstance : Nonempty (K →+* ℂ))
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ι0) ?_)
      have h5 : (Matrix.of fun a b => ι0 (X a b)) = ι0.mapMatrix X := by ext; simp
      rw [h5, ← RingHom.map_det, hX, map_zero]
    · have h1 := h0 (Matrix.GeneralLinearGroup.mkOfDetNeZero X hX)
      rw [hP] at h1
      have he : ent (fun ι => Matrix.GeneralLinearGroup.map ι (Matrix.GeneralLinearGroup.mkOfDetNeZero X hX)) =
          fun x : MatrixCoordinateIndex K n => x.1 (X x.2.1 x.2.2) := by
        funext x; rfl
      rw [he, div_eq_zero_iff] at h1
      rcases h1 with h1 | h1
      · rw [h1, zero_mul]
      · exact absurd h1 (pow_ne_zero _ (detProduct_ne_zero _))
  have h6 := dens_mat (P * DetProductPolynomial₂) hQ (ent k)
  rw [map_mul, eval_Dp_ent] at h6
  rw [hP, (mul_eq_zero.1 h6).resolve_right (detProduct_ne_zero k), zero_div]

end ArtinGaloisProofs.rhogam
