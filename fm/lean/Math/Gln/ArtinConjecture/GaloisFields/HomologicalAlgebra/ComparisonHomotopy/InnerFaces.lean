import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ComparisonHomotopy.Prism
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianPrismHomotopy ArtinGalois.GaussianShuffleComparison

variable {K : Type} [Field K] [NumberField K] {N : ℕ}
section
variable (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
  (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
  (L : X.Z → GL (Fin N) K)

def PIa (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∑ i ∈ range (X.q + 1), (-1 : ℂ) ^ i * ∑ j ∈ range (X.q + 2), (-1 : ℂ) ^ j *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (pr i (extendByZero₂ c'.2) (extendByZero₂ (lab X L c'.1 c'.2)) ∘ sk j) (extendByZero₂ c.2)

def PBa (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∑ i ∈ range X.q, (-1 : ℂ) ^ i * ∑ k : Fin (X.q + 1), (-1 : ℂ) ^ k.val *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v)
      (pr i (extendByZero₂ (c'.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c'.1 c'.2 ∘ k.succAbove))) (extendByZero₂ c.2)

def PIb (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∑ i ∈ range (X.q' + 1), (-1 : ℂ) ^ i * ∑ j ∈ range (X.q' + 2), (-1 : ℂ) ^ j *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (pr i (extendByZero₂ c.2) (extendByZero₂ (lab X L c.1 c.2)) ∘ sk j)

def PBb (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∑ i ∈ range X.q', (-1 : ℂ) ^ i * ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2))
      (pr i (extendByZero₂ (c.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c.1 c.2 ∘ k.succAbove)))
end

section
variable {X : Setup K N} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
  {φ : Setup.Test (K := K) (N := N)}

theorem shuffleSum_sub_eq_prism_terms_left (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hPr : Prism)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) :
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2) -
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ c'.2) (extendByZero₂ c.2) =
      PIa X o P φ L c' c v' v + PBa X o P φ L c' c v' v := by
  unfold PIa PBa
  exact prism_split hPr X.q (fun f => shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) f (extendByZero₂ c.2))
    (fun f f' h => shuffleSum_congr_vertices _ _ _ (comparisonCochain_cocycle hy o _ _ _ _).1 _ _ _ _ h (fun _ _ => rfl)) c'.2 (lab X L c'.1 c'.2)

theorem shuffleSum_sub_eq_prism_terms_right (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hPr : Prism)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) :
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ (lab X L c.1 c.2)) -
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2) =
      PIb X o P φ L c' c v' v + PBb X o P φ L c' c v' v := by
  unfold PIb PBb
  exact prism_split hPr X.q' (fun f => shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) f)
    (fun f f' h => shuffleSum_congr_vertices _ _ _ (comparisonCochain_cocycle hy o _ _ _ _).1 _ _ _ _ (fun _ _ => rfl) h) c.2 (lab X L c.1 c.2)

theorem sum_prismBoundary_left_eq_zero (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L)
    (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z)
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (hc : c ∈ z.support) (v : X.δ → ℂ) :
    (z'.sum fun c' v' => PBa X o P φ L c' c v' v) = 0 := by
  by_cases hq : X.q = 0
  · refine finsupp_sum_eq_zero_of_support _ _ fun c' _ => ?_
    unfold PBa
    rw [Finset.range_eq_empty_iff.2 hq, Finset.sum_empty]
  unfold PBa
  refine finsupp_sum_linearCombination_eq_zero z' (range X.q) (fun i => (-1 : ℂ) ^ i) (fun i c' v' => ∑ k : Fin (X.q + 1), (-1 : ℂ) ^ k.val *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v)
      (pr i (extendByZero₂ (c'.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c'.1 c'.2 ∘ k.succAbove))) (extendByZero₂ c.2)) fun i hi => ?_
  exact alternating_shuffleSum_faces_left_eq_zero X o P φ hy L hL z' hz' (by omega) c.1 v (extendByZero₂ c.2) (pr i) X.q X.q' rfl
    (fun g f1 f2 => prismVertices_map (X.act g) i f1 f2) (fun f1 f2 h => pr_mem_of_lt X.cone X.q i (mem_range.1 hi) f1 f2 h)
    (fun n hn => extendByZero_mem_cone X c.2 (hz.1 c hc) n (by omega))

theorem sum_prismInner_left_eq_zero (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L)
    (hEZ : EilenbergZilberShuffle) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z)
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (hc' : c' ∈ z'.support) (v' : X.δ → ℂ) :
    (z.sum fun c v => PIa X o P φ L c' c v' v) = 0 := by
  have hW : ∀ i ∈ range (X.q + 1), ∀ n ≤ X.q + 1, pr i (extendByZero₂ c'.2) (extendByZero₂ (lab X L c'.1 c'.2)) n ∈ X.cone :=
    fun i hi => pr_mem_of_le X.cone X.q i (by have := mem_range.1 hi; omega) _ _
      (fun n hn => extendByZero_mem_cone X c'.2 (hz'.1 c' hc') n (by omega))
      (fun n hn => extendByZero_mem_cone X _ (lab_mem_cone X L c'.1 c'.2) n (by omega))
  by_cases hq' : X.q' = 0
  · refine finsupp_sum_eq_zero_of_support _ _ fun c hc => ?_
    unfold PIa
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [shuffle_boundary_left_eq_zero hEZ X.cone X.q X.q' hq' _ (comparisonCochain_cocycle hy o _ _ _ _) _ _ (hW i hi)
      (extendByZero_mem_cone X c.2 (hz.1 c hc) 0 (by omega)), mul_zero]
  have e : (z.sum fun c v => PIa X o P φ L c' c v' v) = z.sum fun c v => ∑ i ∈ range (X.q + 1),
      ((-1 : ℂ) ^ i * (-1) ^ X.q) * ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
        shN (X.q + 1) (X.q' - 1) (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (pr i (extendByZero₂ c'.2) (extendByZero₂ (lab X L c'.1 c'.2)))
          (extendByZero₂ (c.2 ∘ k.succAbove)) := by
    refine Finsupp.sum_congr fun c hc => ?_
    unfold PIa
    refine sum_congr rfl fun i hi => ?_
    rw [shuffle_boundary_left_succAbove hEZ X.cone X.q X.q' (by omega) _ (comparisonCochain_cocycle hy o _ _ _ _) _ c.2 (hW i hi)
      (fun n hn => extendByZero_mem_cone X c.2 (hz.1 c hc) n (by omega)), mul_assoc]
  rw [e]
  refine finsupp_sum_linearCombination_eq_zero z (range (X.q + 1)) (fun i => (-1 : ℂ) ^ i * (-1) ^ X.q) (fun i c v =>
    ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val * shN (X.q + 1) (X.q' - 1) (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v)
      (pr i (extendByZero₂ c'.2) (extendByZero₂ (lab X L c'.1 c'.2))) (extendByZero₂ (c.2 ∘ k.succAbove))) fun i hi => ?_
  exact alternating_shuffleSum_faces_right_eq_zero X o P φ hy L hL z hz (by omega) c'.1 v' (pr i (extendByZero₂ c'.2) (extendByZero₂ (lab X L c'.1 c'.2)))
    (fun f1 _ => f1) (X.q + 1) (X.q' - 1) (by omega) (fun _ _ _ => rfl) (fun f1 f2 h m hm => (h m (by omega)).1)
    (hW i hi)

theorem sum_prismBoundary_right_eq_zero (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L)
    (z : X.SimplexChains X.q') (hz : X.Cycle false z) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (v' : X.δ → ℂ) :
    (z.sum fun c v => PBb X o P φ L c' c v' v) = 0 := by
  by_cases hq' : X.q' = 0
  · refine finsupp_sum_eq_zero_of_support _ _ fun c _ => ?_
    unfold PBb
    rw [Finset.range_eq_empty_iff.2 hq', Finset.sum_empty]
  unfold PBb
  refine finsupp_sum_linearCombination_eq_zero z (range X.q') (fun i => (-1 : ℂ) ^ i) (fun i c v => ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
    shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2))
      (pr i (extendByZero₂ (c.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c.1 c.2 ∘ k.succAbove)))) fun i hi => ?_
  exact alternating_shuffleSum_faces_right_eq_zero X o P φ hy L hL z hz (by omega) c'.1 v' (extendByZero₂ (lab X L c'.1 c'.2)) (pr i) X.q X.q' rfl
    (fun g f1 f2 => prismVertices_map (X.act g) i f1 f2) (fun f1 f2 h => pr_mem_of_lt X.cone X.q' i (mem_range.1 hi) f1 f2 h)
    (fun n hn => extendByZero_mem_cone X _ (lab_mem_cone X L c'.1 c'.2) n (by omega))

theorem sum_prismInner_right_eq_zero (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L)
    (hEZ : EilenbergZilberShuffle) (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z)
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (hc : c ∈ z.support) (v : X.δ → ℂ) :
    (z'.sum fun c' v' => PIb X o P φ L c' c v' v) = 0 := by
  have hW : ∀ i ∈ range (X.q' + 1), ∀ n ≤ X.q' + 1, pr i (extendByZero₂ c.2) (extendByZero₂ (lab X L c.1 c.2)) n ∈ X.cone :=
    fun i hi => pr_mem_of_le X.cone X.q' i (by have := mem_range.1 hi; omega) _ _
      (fun n hn => extendByZero_mem_cone X c.2 (hz.1 c hc) n (by omega))
      (fun n hn => extendByZero_mem_cone X _ (lab_mem_cone X L c.1 c.2) n (by omega))
  by_cases hq : X.q = 0
  · refine finsupp_sum_eq_zero_of_support _ _ fun c' _ => ?_
    unfold PIb
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [shuffle_boundary_right_eq_zero hEZ X.cone X.q X.q' hq _ (comparisonCochain_cocycle hy o _ _ _ _) _ _
      (extendByZero_mem_cone X _ (lab_mem_cone X L c'.1 c'.2) 0 (by omega)) (hW i hi), mul_zero]
  have e : (z'.sum fun c' v' => PIb X o P φ L c' c v' v) = z'.sum fun c' v' => ∑ i ∈ range (X.q' + 1),
      ((-1 : ℂ) ^ i * (-1) ^ (X.q - 1)) * ∑ j : Fin (X.q + 1), (-1 : ℂ) ^ j.val *
        shN (X.q - 1) (X.q' + 1) (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2 ∘ j.succAbove))
          (pr i (extendByZero₂ c.2) (extendByZero₂ (lab X L c.1 c.2))) := by
    refine Finsupp.sum_congr fun c' _ => ?_
    unfold PIb
    refine sum_congr rfl fun i hi => ?_
    rw [shuffle_boundary_right_succAbove hEZ X.cone X.q X.q' (by omega) _ (comparisonCochain_cocycle hy o _ _ _ _) (lab X L c'.1 c'.2) _
      (fun n hn => extendByZero_mem_cone X _ (lab_mem_cone X L c'.1 c'.2) n (by omega)) (hW i hi), mul_assoc]
  rw [e]
  refine finsupp_sum_linearCombination_eq_zero z' (range (X.q' + 1)) (fun i => (-1 : ℂ) ^ i * (-1) ^ (X.q - 1)) (fun i c' v' =>
    ∑ j : Fin (X.q + 1), (-1 : ℂ) ^ j.val * shN (X.q - 1) (X.q' + 1) (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v)
      (extendByZero₂ (lab X L c'.1 c'.2 ∘ j.succAbove)) (pr i (extendByZero₂ c.2) (extendByZero₂ (lab X L c.1 c.2)))) fun i hi => ?_
  exact alternating_shuffleSum_faces_left_eq_zero X o P φ hy L hL z' hz' (by omega) c.1 v (pr i (extendByZero₂ c.2) (extendByZero₂ (lab X L c.1 c.2)))
    (fun _ f2 => f2) (X.q - 1) (X.q' + 1) (by omega) (fun _ _ _ => rfl) (fun f1 f2 h m hm => (h m (by omega)).2)
    (hW i hi)
end

end ArtinGaloisProofs.ComparisonHomotopy
