import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ComparisonHomotopy.InnerFaces
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianPrismHomotopy ArtinGalois.GaussianShuffleComparison

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem half2 {X : Setup K N} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    {φ : Setup.Test (K := K) (N := N)} (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (hPr : Prism) (hEZ : EilenbergZilberShuffle)
    (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z) :
    (z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2) -
        shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ c'.2) (extendByZero₂ c.2)) = 0 := by
  have e : (z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2) -
        shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ c'.2) (extendByZero₂ c.2)) =
      z'.sum fun c' v' => z.sum fun c v => PIa X o P φ L c' c v' v + PBa X o P φ L c' c v' v :=
    Finsupp.sum_congr fun c' _ => Finsupp.sum_congr fun c _ => shuffleSum_sub_eq_prism_terms_left hy o L hPr c' c _ _
  rw [e]
  simp only [Finsupp.sum_add]
  rw [finsupp_sum_eq_zero_of_support z' (fun c' v' => z.sum fun c v => PIa X o P φ L c' c v' v)
    (fun c' hc' => sum_prismInner_left_eq_zero hy o L hL hEZ z' z hz' hz c' hc' (z' c')), zero_add,
    Finsupp.sum_comm z' z (fun c' v' c v => PBa X o P φ L c' c v' v)]
  exact finsupp_sum_eq_zero_of_support z _ fun c hc => sum_prismBoundary_left_eq_zero hy o L hL z' z hz' hz c hc (z c)

theorem half1 {X : Setup K N} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    {φ : Setup.Test (K := K) (N := N)} (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (hPr : Prism) (hEZ : EilenbergZilberShuffle)
    (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z) :
    (z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ (lab X L c.1 c.2)) -
        shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2)) = 0 := by
  have e : (z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ (lab X L c.1 c.2)) -
        shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ c.2)) =
      z'.sum fun c' v' => z.sum fun c v => PIb X o P φ L c' c v' v + PBb X o P φ L c' c v' v :=
    Finsupp.sum_congr fun c' _ => Finsupp.sum_congr fun c _ => shuffleSum_sub_eq_prism_terms_right hy o L hPr c' c _ _
  rw [e]
  simp only [Finsupp.sum_add]
  rw [Finsupp.sum_comm z' z (fun c' v' c v => PIb X o P φ L c' c v' v),
    finsupp_sum_eq_zero_of_support z (fun c v => z'.sum fun c' v' => PIb X o P φ L c' c v' v)
      (fun c hc => sum_prismInner_right_eq_zero hy o L hL hEZ z' z hz' hz c hc (z c)), zero_add]
  exact finsupp_sum_eq_zero_of_support z' _ fun c' _ => sum_prismBoundary_right_eq_zero hy o L hL z hz c' (z' c')

theorem main {X : Setup K N} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    {φ : Setup.Test (K := K) (N := N)} (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (hPr : Prism) (hEZ : EilenbergZilberShuffle)
    (z' : X.SimplexChains X.q) (z : X.SimplexChains X.q') (hz' : X.Cycle true z') (hz : X.Cycle false z) :
    labelledShuffle X o P φ L z' z = X.shuffleCocycle o P φ z' z := by
  have e1 : labelledShuffle X o P φ L z' z = z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ (lab X L c'.1 c'.2)) (extendByZero₂ (lab X L c.1 c.2)) := rfl
  have e2 : X.shuffleCocycle o P φ z' z = z'.sum fun c' v' => z.sum fun c v =>
      shN X.q X.q' (ShuffleSummandOnPairs X o P φ c'.1 c.1 v' v) (extendByZero₂ c'.2) (extendByZero₂ c.2) := rfl
  have h1 := half1 hy o L hL hPr hEZ z' z hz' hz
  have h2 := half2 hy o L hL hPr hEZ z' z hz' hz
  simp only [Finsupp.sum_sub] at h1 h2
  rw [e1, e2]
  linear_combination h1 + h2

end ArtinGaloisProofs.ComparisonHomotopy

theorem ArtinGalois.GaussianPrismHomotopy.compHomJ_holds : ArtinGalois.GaussianPrismHomotopy.CompHomJ := by
  unfold ArtinGalois.GaussianPrismHomotopy.CompHomJ ArtinGalois.GaussianShuffleComparison.CompHom
  intro hSourceGaloisDataForLargePrimes hGC hGE hEZ hPr K _ _ N X o L P φ _ hLab hP hφ h0 z' z hz' hz
  exact ArtinGaloisProofs.ComparisonHomotopy.main ⟨hSourceGaloisDataForLargePrimes, hGC, hGE, hP, hφ, h0⟩ o L hLab hPr hEZ z' z hz' hz
