import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealQuadraticExtension

open NumberField Polynomial

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationRationalSquares
open GeneralLinearForms.ArchimedeanConverse

theorem rat_sq (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have h1 : ((r : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  have h2 : Real.sqrt 2 = |(r : ℝ)| := by rw [← h1, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, by rw [h2]; push_cast; rfl⟩

theorem real_of_sq (z : ℂ) (h : z ^ 2 = 2) : (starRingEnd ℂ) z = z := by
  rw [Complex.conj_eq_iff_im]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at hre him
  by_contra hy
  have hx : z.re = 0 := by
    have : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hy
  rw [hx] at hre
  nlinarith [mul_self_nonneg z.im]

theorem main : RealQuadraticExtensionExists := by
  intro F _ _ _ hF
  let f : F[X] := X ^ 2 - C 2
  have hm : f.Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hd : f.natDegree = 2 := natDegree_X_pow_sub_C
  have hirr : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; simp) fun a ha => ?_
    have h2 : a ^ 2 = 2 := by
      have : a ^ 2 - 2 = 0 := by simpa [f, IsRoot] using ha
      exact sub_eq_zero.1 this
    have hbt : (⊥ : Subalgebra ℚ F) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hF
    have ha' : a ∈ (⊥ : Subalgebra ℚ F) := by rw [hbt]; exact Algebra.mem_top
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 ha'
    refine rat_sq r ((algebraMap ℚ F).injective ?_)
    rw [map_pow, h2, map_ofNat]
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  let K := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  haveI : Module.Finite F K := pb.finite
  haveI : NumberField K := NumberField.of_module_finite F K
  have hfin : Module.finrank F K = 2 := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hd]
  have hroot : (AdjoinRoot.root f) ^ 2 = 2 := by
    have := AdjoinRoot.eval₂_root f
    have h0 : (AdjoinRoot.root f) ^ 2 - (AdjoinRoot.of f) 2 = 0 := by simpa [f, eval₂_sub, eval₂_pow] using this
    rw [map_ofNat] at h0
    exact sub_eq_zero.1 h0
  haveI : IsTotallyReal K := ⟨fun v => by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    refine AdjoinRoot.ringHom_ext ?_ ?_
    · have hr : ComplexEmbedding.IsReal (v.embedding.comp (AdjoinRoot.of f)) := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
      have := ComplexEmbedding.isReal_iff.1 hr
      ext a
      exact RingHom.congr_fun this a
    · show (starRingEnd ℂ) (v.embedding (AdjoinRoot.root f)) = _
      exact real_of_sq _ (by rw [← map_pow, hroot, map_ofNat])⟩
  haveI : Algebra.IsQuadraticExtension F K := { finrank_eq_two' := hfin }
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.IsQuadraticExtension.isGalois F K, hfin, ?_⟩
  rw [← Module.finrank_mul_finrank ℚ F K, hF, hfin]; norm_num

end GeneralLinearForms.Proofs₂.ApproximationRationalSquares
