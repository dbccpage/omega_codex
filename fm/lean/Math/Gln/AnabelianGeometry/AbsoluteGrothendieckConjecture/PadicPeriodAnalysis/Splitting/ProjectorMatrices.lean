import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ProjectorMatricesStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g n : ℕ}

theorem matrix_mul_apply_eq_mulVec_column (A B : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')) (i j : Fin n) :
    (A * B) i j = A.mulVec (fun k => B k j) i := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem col_sec {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e) (j : Fin n) :
    (fun k => e k j) ∈ idempotentBundleSections e r :=
  ⟨fun k => he k j, by funext i; rw [← matrix_mul_apply_eq_mulVec_column, hee]⟩

theorem sec_expand {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    w = ∑ j, w j • (fun k => e k j) := by
  calc w = e.mulVec w := hw.2.symm
    _ = ∑ j, w j • (fun k => e k j) := by
      funext i
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem isSectionProjector_map_zero {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) : π 0 = 0 := by
  have h := hπ.2.1 0 (sec_zero_mem e r) 0 (sec_zero_mem e r)
  rw [add_zero] at h
  calc π 0 = π 0 + π 0 - π 0 := by abel
    _ = π 0 - π 0 := by rw [← h]
    _ = 0 := sub_self _

theorem isSectionProjector_map_sum_smul {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin g) C')
    (v : ι → Fin n → MvPowerSeries (Fin g) C') (hf : ∀ j ∈ s, f j ∈ tateAlgebraEqualRadius C' g r)
    (hv : ∀ j ∈ s, v j ∈ idempotentBundleSections e r) :
    π (∑ j ∈ s, f j • v j) = ∑ j ∈ s, f j • π (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSectionProjector_map_zero hπ
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hfj := hf j (Finset.mem_insert_self _ _)
    have hvj := hv j (Finset.mem_insert_self _ _)
    have hs : ∑ i ∈ s, f i • v i ∈ idempotentBundleSections e r :=
      sec_sum_mem s _ fun i hi => sec_smul_mem (hf i (Finset.mem_insert_of_mem hi))
        (hv i (Finset.mem_insert_of_mem hi))
    rw [hπ.2.1 _ (sec_smul_mem hfj hvj) _ hs, hπ.2.2.1 _ hfj _ hvj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hv i (Finset.mem_insert_of_mem hi))]

theorem colM_sec {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) (j : Fin n) : (fun i => matrixOfProjector e π i j) ∈ idempotentBundleSections e r :=
  hπ.1 _ (col_sec he hee j)

theorem matrixOfProjector_mulVec {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) :
    (matrixOfProjector e π).mulVec w = π w := by
  have h := isSectionProjector_map_sum_smul hπ Finset.univ w (fun j => fun k => e k j) (fun j _ => hw.1 j)
    (fun j _ => col_sec he hee j)
  rw [← sec_expand hw] at h
  rw [h]
  funext i
  rw [Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, matrixOfProjector, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matOf_mem {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) (i j : Fin n) : matrixOfProjector e π i j ∈ tateAlgebraEqualRadius C' g r :=
  (colM_sec he hee hπ j).1 i

theorem matOf_idem {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) : matrixOfProjector e π * matrixOfProjector e π = matrixOfProjector e π := by
  refine Matrix.ext fun i j => ?_
  rw [matrix_mul_apply_eq_mulVec_column, matrixOfProjector_mulVec he hee hπ (colM_sec he hee hπ j)]
  show π (π (fun k => e k j)) i = π (fun k => e k j) i
  rw [hπ.2.2.2 _ (col_sec he hee j)]

theorem e_matOf {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) : e * matrixOfProjector e π = matrixOfProjector e π := by
  refine Matrix.ext fun i j => ?_
  rw [matrix_mul_apply_eq_mulVec_column, (colM_sec he hee hπ j).2]

theorem matOf_e {r : ℝ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')}
    (he : ∀ i j, e i j ∈ tateAlgebraEqualRadius C' g r) (hee : e * e = e)
    {π : (Fin n → MvPowerSeries (Fin g) C') → (Fin n → MvPowerSeries (Fin g) C')}
    (hπ : isSectionProjector e r π) : matrixOfProjector e π * e = matrixOfProjector e π := by
  refine Matrix.ext fun i j => ?_
  rw [matrix_mul_apply_eq_mulVec_column, matrixOfProjector_mulVec he hee hπ (col_sec he hee j)]
  rfl

theorem matrixOfProjectorSpec_thm : matrixOfProjectorSpec := by
  intro C' _ _ g n r _ e he hee π hπ
  exact ⟨matOf_mem he hee hπ, fun w hw => matrixOfProjector_mulVec he hee hπ hw,
    matOf_idem he hee hπ, e_matOf he hee hπ, matOf_e he hee hπ⟩

theorem matrixOfProjectorOrthogonalSum_thm : matrixOfProjectorOrthogonalSum := by
  intro C' _ _ g n r _ e he hee ι s π hπ
  refine ⟨fun b hb b' hb' h => ?_, fun h => ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [matrix_mul_apply_eq_mulVec_column, matrixOfProjector_mulVec he hee (hπ b hb) (colM_sec he hee (hπ b' hb') j),
      Matrix.zero_apply]
    show π b (π b' (fun k => e k j)) i = 0
    rw [h _ (col_sec he hee j)]
    rfl
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.sum_apply]
    have h1 := congrFun (h _ (col_sec he hee j)) i
    rw [Finset.sum_apply] at h1
    exact h1

theorem matrixOfProjectorRestriction_thm : matrixOfProjectorRestriction := by
  intro C' _ _ g n r r' hr' hle e e' he hee he' he'e' hee' he'e π π' hπ hπ' hag
  have hMM := matOf_idem he hee hπ
  have heM := e_matOf he hee hπ
  have hsec' : ∀ l, (fun k => e k l) ∈ idempotentBundleSections e' r' := fun l =>
    ⟨(vnorm_restr hr' hle (fun k => he k l)).1, by funext i; rw [← matrix_mul_apply_eq_mulVec_column, he'e]⟩
  have hcol : ∀ j, (fun k => e' k j) = ∑ l, e' l j • (fun k => e k l) := by
    intro j
    funext k
    conv_lhs => rw [← hee']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hag' : ∀ l, π' (fun k => e k l) = π (fun k => e k l) := fun l =>
    hag _ (col_sec he hee l)
  have hM' : matrixOfProjector e' π' = matrixOfProjector e π * e' := by
    refine Matrix.ext fun i j => ?_
    rw [matrix_mul_apply_eq_mulVec_column]
    show π' (fun k => e' k j) i = _
    conv_lhs => rw [hcol j]
    rw [isSectionProjector_map_sum_smul hπ' Finset.univ (fun l => e' l j) (fun l => fun k => e k l)
      (fun l _ => he' l j) (fun l _ => hsec' l)]
    simp only [hag']
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, matrixOfProjector, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have he'M : e' * matrixOfProjector e π = matrixOfProjector e π := by
    rw [← heM, ← Matrix.mul_assoc, he'e]
  refine ⟨?_, ?_⟩
  · rw [hM', ← Matrix.mul_assoc, hMM]
  · rw [hM', Matrix.mul_assoc, he'M, hMM]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
