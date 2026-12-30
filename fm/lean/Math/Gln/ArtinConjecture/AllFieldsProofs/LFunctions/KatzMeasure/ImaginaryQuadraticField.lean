import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ExistenceStatement
set_option autoImplicit false
noncomputable section
open NumberField NumberField.ComplexEmbedding
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzImaginaryQuadraticField

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]

theorem two_emb (quad : Module.finrank ℚ E = 2) [IsTotallyComplex E] (ιE : E →+* ℂ) :
    conjugate ιE ≠ ιE ∧ ∀ σ : E →+* ℂ, σ = ιE ∨ σ = conjugate ιE := by
  have ne : conjugate ιE ≠ ιE := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal ιE (ComplexEmbedding.isReal_iff.2 h)
  refine ⟨ne, fun σ => ?_⟩
  have hu : ({ιE, conjugate ιE} : Finset (E →+* ℂ)) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_pair ne.symm, Embeddings.card, quad])
  have := hu ▸ Finset.mem_univ σ
  simpa using this

theorem discr_pair (quad : Module.finrank ℚ E = 2) [IsTotallyComplex E] (ιE : E →+* ℂ) (x : 𝓞 E) :
    ∃ n : ℤ, ((n * discr E : ℤ) : ℂ) = (conjugate ιE x - ιE x) ^ 2 := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, quad]
  let e := Fintype.equivFinOfCardEq hcard
  let b := (RingOfIntegers.basis E).reindex e
  let v : Fin 2 → 𝓞 E := ![1, x]
  let M := b.toMatrix v
  let w : Fin 2 → E := fun i => integralBasis E (e.symm i)
  have hv : (fun i => (v i : E)) = Matrix.vecMul w ((M.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ E)) := by
    funext j
    conv_lhs => rw [← b.sum_toMatrix_smul_self v j]
    simp [Matrix.vecMul, dotProduct, M, w, b, mul_comm]
  refine ⟨M.det ^ 2, ?_⟩
  have h1 : Algebra.discr ℚ (fun i => (v i : E)) = ((M.det ^ 2 * discr E : ℤ) : ℚ) := by
    rw [hv, Algebra.discr_of_matrix_vecMul]
    have hw : Algebra.discr ℚ w = Algebra.discr ℚ (integralBasis E) :=
      Algebra.discr_reindex ℚ (integralBasis E) e
    rw [hw, ← coe_discr E, Int.cast_mul, Int.cast_pow, Int.cast_det]
  let f : Fin 2 → (E →ₐ[ℚ] ℂ) := ![ιE.toRatAlgHom, (conjugate ιE).toRatAlgHom]
  have ne := (two_emb quad ιE).1
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card, AlgHom.card, quad]
    refine ⟨fun i j h => ?_, by simp⟩
    have h' := congrArg (fun g : E →ₐ[ℚ] ℂ => g.toRingHom) h
    fin_cases i <;> fin_cases j <;> simp [f] at h' ⊢
    · exact ne h'.symm
    · exact ne h'
  have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (fun i => (v i : E)) (Equiv.ofBijective f hf)
  rw [h1] at h2
  simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.det_fin_two, f, v] using h2

theorem not_dvd_discr (j : ℂ ≃+* PadicAlgCl p) (ιE : E →+* ℂ) (quad : Module.finrank ℚ E = 2) [IsTotallyComplex E]
    (x : 𝓞 E) (h1 : ‖(algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom (ιE x)‖ < 1)
    (h2 : 1 ≤ ‖(algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom (conjugate ιE x)‖) :
    ¬ (p : ℤ) ∣ discr E := by
  intro hd
  set ι := (algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom
  obtain ⟨n, hn⟩ := discr_pair quad ιE x
  have hlt : ‖((n * discr E : ℤ) : ℂ_[p])‖ < 1 := by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_intCast_lt_one_iff.2 (hd.mul_left n)
  have he := congrArg ι hn
  rw [map_intCast, map_pow, map_sub] at he
  rw [he, norm_pow] at hlt
  have hm : ‖ι (conjugate ιE x) - ι (ιE x)‖ = ‖ι (conjugate ιE x)‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; linarith), norm_neg]
    exact max_eq_left (by linarith)
  rw [hm] at hlt
  nlinarith

end ArtinAllFieldsLemmas.KatzImaginaryQuadraticField

open ArtinAllFieldsLemmas.KatzImaginaryQuadraticField in
theorem ArtinAllFieldsProofs.Z.X.headFacts_holds : ArtinAllFieldsProofs.Z.X.HeadFacts := by
  unfold ArtinAllFieldsProofs.Z.X.HeadFacts
  intro p _ j E _ _ ιE hs
  have : IsTotallyComplex E := hs.imag
  obtain ⟨ne, two⟩ := two_emb hs.quad ιE
  obtain ⟨x, hx1, hx2⟩ := hs.split
  have : Algebra.IsQuadraticExtension ℚ E := ⟨hs.quad⟩
  refine ⟨IsCMField.ofCMExtension ℚ E, not_dvd_discr j ιE hs.quad x hx1 hx2, fun σ => ?_, fun odd => ?_⟩
  · rcases two σ with rfl | rfl
    · simp [ne]
    · simp [ne, show conjugate (conjugate ιE) = ιE from star_star ιE]
  · refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨⟨σ, hσ, hi⟩, τ, hτ, hi'⟩ := hw
    have h1 : σ = ιE := Finset.mem_singleton.1 hσ
    have h2 : τ = conjugate ιE := (two τ).resolve_left fun h => hτ (Finset.mem_singleton.2 h)
    subst h1; subst h2
    exact absurd ((hi' x).1 ((hi x).2 hx1)) (not_lt.2 hx2)
