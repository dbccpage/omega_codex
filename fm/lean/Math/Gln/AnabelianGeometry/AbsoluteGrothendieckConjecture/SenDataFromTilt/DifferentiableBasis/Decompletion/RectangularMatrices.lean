import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Decompletion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.MatrixAlgebra

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices Filter Topology

noncomputable section

variable {S : Type} [NormedCommRing S] [IsUltrametricDist S]

def rectMatrixMul {I J K : Type} (a : I → J → S) (b : J → K → S) : I → K → S :=
  fun i k => ∑' j, a i j * b j k

def isRectCzeroMatrix {I J : Type} (a : I → J → S) : Prop :=
  (∃ C : ℝ, ∀ i j, ‖a i j‖ ≤ C) ∧ ∀ j, Tendsto (fun i => a i j) cofinite (𝓝 0)

theorem isRectCzeroMatrix_of_isMat {I : Type} {a : I → I → S} (h : isNullColMatrix a) : isRectCzeroMatrix a := h

theorem isMat_of_RMat {I : Type} {a : I → I → S} (h : isRectCzeroMatrix a) : isNullColMatrix a := h

theorem exists_bound_of_isRectCzeroMatrix {I J : Type} {a : I → J → S} (ha : isRectCzeroMatrix a) :
    ∃ C, 0 ≤ C ∧ ∀ i j, ‖a i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := ha.1
  exact ⟨max C 0, le_max_right _ _, fun i j => (hC i j).trans (le_max_left _ _)⟩

theorem tendsto_mul_of_bdd {J : Type} {f g : J → S} {C : ℝ} (hf : ∀ k, ‖f k‖ ≤ C)
    (hg : Tendsto g cofinite (𝓝 0)) : Tendsto (fun k => f k * g k) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have := hg.const_mul (max C 0)
  rw [mul_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) this
  calc ‖f k * g k‖ ≤ ‖f k‖ * ‖g k‖ := norm_mul_le _ _
    _ ≤ max C 0 * ‖g k‖ := mul_le_mul_of_nonneg_right ((hf k).trans (le_max_left _ _))
        (norm_nonneg _)

theorem tendsto_entry_mul_entry_cofinite_prod {J K L : Type} {b : J → K → S} {c : K → L → S} (hb : isRectCzeroMatrix b)
    (hc : isRectCzeroMatrix c) (l : L) :
    Tendsto (fun q : J × K => b q.1 q.2 * c q.2 l) cofinite (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_isRectCzeroMatrix hb
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_isRectCzeroMatrix hc
  have hB1 : 0 < B + 1 := by linarith
  have hC1 : 0 < C + 1 := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hF : {m | ¬ ‖c m l‖ < ε / (B + 1)}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (hc.2 l) _ (div_pos hε hB1))
  have hG : ∀ m, {k | ¬ ‖b k m‖ < ε / (C + 1)}.Finite := fun m => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (hb.2 m) _ (div_pos hε hC1))
  rw [eventually_cofinite]
  refine (hF.biUnion fun m _ => (hG m).prod (Set.finite_singleton m)).subset ?_
  rintro ⟨k, m⟩ hkm
  have hkm' : ε ≤ ‖b k m * c m l‖ := by simpa using hkm
  by_contra hcon
  by_cases hm : ‖c m l‖ < ε / (B + 1)
  · have : ‖b k m * c m l‖ < ε := calc
        ‖b k m * c m l‖ ≤ ‖b k m‖ * ‖c m l‖ := norm_mul_le _ _
        _ ≤ (B + 1) * ‖c m l‖ :=
            mul_le_mul_of_nonneg_right (by linarith [hB k m]) (norm_nonneg _)
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hm hB1
        _ = ε := by field_simp
    linarith
  · by_cases hk : ‖b k m‖ < ε / (C + 1)
    · have : ‖b k m * c m l‖ < ε := calc
          ‖b k m * c m l‖ ≤ ‖b k m‖ * ‖c m l‖ := norm_mul_le _ _
          _ ≤ ‖b k m‖ * (C + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hC m l]) (norm_nonneg _)
          _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hk hC1
          _ = ε := by field_simp
      linarith
    · exact hcon (Set.mem_biUnion (x := m) hm (Set.mk_mem_prod hk (Set.mem_singleton m)))

theorem rectMatrixMul_le {I J K : Type} {a : I → J → S} {b : J → K → S} {A B : ℝ} (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA : ∀ i j, ‖a i j‖ ≤ A) (hB : ∀ j k, ‖b j k‖ ≤ B) (i : I) (k : K) :
    ‖rectMatrixMul a b i k‖ ≤ A * B :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hA0 hB0)
    fun j => (norm_mul_le _ _).trans (mul_le_mul (hA i j) (hB j k) (norm_nonneg _) hA0)

variable [CompleteSpace S]

theorem summable_mul_of_isRectCzeroMatrix {I J K : Type} {a : I → J → S} {b : J → K → S} {A : ℝ}
    (hA : ∀ i j, ‖a i j‖ ≤ A) (hb : isRectCzeroMatrix b) (i : I) (k : K) :
    Summable (fun j => a i j * b j k) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_mul_of_bdd (fun j => hA i j) (hb.2 k))

theorem isRectCzeroMatrix_mul {I J K : Type} {a : I → J → S} {b : J → K → S} (ha : isRectCzeroMatrix a)
    (hb : isRectCzeroMatrix b) : isRectCzeroMatrix (rectMatrixMul a b) := by
  obtain ⟨A, hA0, hA⟩ := exists_bound_of_isRectCzeroMatrix ha
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_isRectCzeroMatrix hb
  refine ⟨⟨A * B, rectMatrixMul_le hA0 hB0 hA hB⟩, fun k => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA1 : 0 < A + 1 := by linarith
  have hB1 : 0 < B + 1 := by linarith
  have hF : {j | ¬ ‖b j k‖ < ε / (2 * (A + 1))}.Finite := by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (hb.2 k) _
        (div_pos hε (mul_pos two_pos hA1)))
  have hG : ∀ j, {i | ¬ ‖a i j‖ < ε / (2 * (B + 1))}.Finite := fun j => by
    simpa only [dist_zero_right] using
      eventually_cofinite.1 (Metric.tendsto_nhds.1 (ha.2 j) _
        (div_pos hε (mul_pos two_pos hB1)))
  rw [eventually_cofinite]
  refine (hF.biUnion fun j _ => hG j).subset ?_
  intro i hi
  have hi' : ε ≤ ‖rectMatrixMul a b i k‖ := by simpa using hi
  by_contra hcon
  have hsmall : ∀ j, ¬ ‖b j k‖ < ε / (2 * (A + 1)) → ‖a i j‖ < ε / (2 * (B + 1)) := by
    intro j hj
    by_contra h'
    exact hcon (Set.mem_biUnion (x := j) hj h')
  have hle : ‖rectMatrixMul a b i k‖ ≤ ε / 2 := by
    unfold rectMatrixMul
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le fun j => ?_
    by_cases hj : ‖b j k‖ < ε / (2 * (A + 1))
    · calc ‖a i j * b j k‖ ≤ ‖a i j‖ * ‖b j k‖ := norm_mul_le _ _
        _ ≤ (A + 1) * (ε / (2 * (A + 1))) :=
            mul_le_mul (by linarith [hA i j]) hj.le (norm_nonneg _) hA1.le
        _ = ε / 2 := by field_simp
    · calc ‖a i j * b j k‖ ≤ ‖a i j‖ * ‖b j k‖ := norm_mul_le _ _
        _ ≤ (ε / (2 * (B + 1))) * (B + 1) :=
            mul_le_mul (hsmall j hj).le (by linarith [hB j k]) (norm_nonneg _)
              (div_pos hε (mul_pos two_pos hB1)).le
        _ = ε / 2 := by field_simp
  linarith [half_lt_self hε]

theorem rectMatrixMul_assoc {I J K L : Type} {a : I → J → S} {b : J → K → S} {c : K → L → S}
    {A : ℝ} (hA : ∀ i j, ‖a i j‖ ≤ A) (hb : isRectCzeroMatrix b) (hc : isRectCzeroMatrix c) :
    rectMatrixMul (rectMatrixMul a b) c = rectMatrixMul a (rectMatrixMul b c) := by
  funext i l
  simp only [rectMatrixMul]
  have hsum : Summable (Function.uncurry fun k m => a i k * (b k m * c m l)) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_mul_of_bdd (f := fun q : J × K => a i q.1) (fun q => hA i q.1)
        (tendsto_entry_mul_entry_cofinite_prod hb hc l))
  obtain ⟨B, -, hB⟩ := exists_bound_of_isRectCzeroMatrix hb
  calc ∑' m, (∑' k, a i k * b k m) * c m l
      = ∑' m, ∑' k, a i k * (b k m * c m l) := by
        refine tsum_congr fun m => ?_
        rw [← (summable_mul_of_isRectCzeroMatrix hA hb i m).tsum_mul_right]
        exact tsum_congr fun k => mul_assoc _ _ _
    _ = ∑' k, ∑' m, a i k * (b k m * c m l) := hsum.tsum_comm
    _ = ∑' k, a i k * ∑' m, b k m * c m l := by
        refine tsum_congr fun k => ?_
        rw [(summable_mul_of_isRectCzeroMatrix hB hc k l).tsum_mul_left]

theorem map_rectMatrixMul {I J K : Type} (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) {a : I → J → S}
    {b : J → K → S} {A : ℝ} (hA : ∀ i j, ‖a i j‖ ≤ A) (hb : isRectCzeroMatrix b) (i : I) (k : K) :
    f (rectMatrixMul a b i k) = rectMatrixMul (fun i j => f (a i j)) (fun j k => f (b j k)) i k := by
  have hc : Continuous f :=
    AddMonoidHomClass.continuous_of_bound f 1 (fun x => by rw [hf, one_mul])
  have h := (summable_mul_of_isRectCzeroMatrix hA hb i k).hasSum.map f hc
  simp only [Function.comp_def, map_mul] at h
  exact h.tsum_eq.symm

theorem isRectCzeroMatrix_map {I J : Type} (f : S →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) {a : I → J → S}
    (ha : isRectCzeroMatrix a) : isRectCzeroMatrix (fun i j => f (a i j)) := by
  obtain ⟨A, hA⟩ := ha.1
  refine ⟨⟨A, fun i j => by rw [hf]; exact hA i j⟩, fun j => ?_⟩
  have h := ha.2 j
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  simpa only [hf] using h

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
