import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ComparisonHomotopy.LabelEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianPrismHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem shuffleSum_comp_left {V : Type} (p p' : ℕ) (C : (ℕ → V × V) → ℂ) (f : V → V) (x' x : ℕ → V) :
    shN p p' C (fun n => f (x' n)) x = shN p p' (fun w => C (fun n => (f (w n).1, (w n).2))) x' x := rfl

theorem shuffleSum_comp_right {V : Type} (p p' : ℕ) (C : (ℕ → V × V) → ℂ) (f : V → V) (x' x : ℕ → V) :
    shN p p' C x' (fun n => f (x n)) = shN p p' (fun w => C (fun n => ((w n).1, f (w n).2))) x' x := rfl

theorem cyc_lin (X : Setup K N) (dual : Bool) {n : ℕ} (z : X.SimplexChains n) (hz : X.Cycle dual z) (hn : 0 < n)
    (Λ : FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H) → (X.δ → ℂ) → ℂ)
    (hlin : ∀ a y, (∀ i, y i ∈ X.cone) → ∀ v, Λ a y v = ∑ s, v s * Λ a y (Pi.single s 1))
    (heqv : ∀ (g : GL (Fin N) K) a, ∀ u ∈ X.U, ∀ y, (∀ i, y i ∈ X.cone) → ∀ v,
      Λ (iK K N g * a * u) (fun i => X.act g (y i)) v = Λ a y ((X.ρ (!dual) g)ᵀ *ᵥ v)) :
    (z.sum fun c v => ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val * Λ c.1 (c.2 ∘ i.succAbove) v) = 0 := by
  have hF := hz.2 (fun a y s => Λ a y (Pi.single s 1)) hn (by
    intro g a u hu y hy
    funext s
    rw [heqv g a u hu y hy, hlin a y hy]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply])
  rw [← hF]
  apply Finsupp.sum_congr
  intro c hc
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [hlin c.1 (c.2 ∘ i.succAbove) (fun j => hz.1 c hc _) (z c)]
  simp [dotProduct, mul_comm]

section
variable (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
  (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))

theorem extendByZero_mem_cone {n : ℕ} (y : Fin n → X.H) (hy : ∀ i, y i ∈ X.cone) (m : ℕ) (hm : m < n) : extendByZero₂ y m ∈ X.cone := by
  rw [extendByZero₂, dif_pos hm]; exact hy _

theorem lab_mem_cone (L : X.Z → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} (y : Fin n → X.H) (j : Fin n) :
    lab X L a y j ∈ X.cone := ptγ_cone X _

theorem alternating_shuffleSum_faces_left_eq_zero (hy : Hy X P φ) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (z' : X.SimplexChains X.q) (hz' : X.Cycle true z')
    (hq : 0 < X.q) (b : FiniteAdelicGeneralLinear₂ K N) (w : X.δ → ℂ) (Y : ℕ → X.H)
    (Φ : (ℕ → X.H) → (ℕ → X.H) → ℕ → X.H) (p p' : ℕ) (hpp : p + p' = X.q + X.q')
    (hΦg : ∀ (g : GL (Fin N) K) f1 f2,
      Φ (fun n => X.act g (f1 n)) (fun n => X.act g (f2 n)) = fun n => X.act g (Φ f1 f2 n))
    (hΦc : ∀ f1 f2, (∀ n < X.q, f1 n ∈ X.cone ∧ f2 n ∈ X.cone) → ∀ m ≤ p, Φ f1 f2 m ∈ X.cone)
    (hY : ∀ m ≤ p', Y m ∈ X.cone) :
    (z'.sum fun c' v' => ∑ k : Fin (X.q + 1), (-1 : ℂ) ^ k.val *
      shN p p' (ShuffleSummandOnPairs X o P φ c'.1 b v' w)
        (Φ (extendByZero₂ (c'.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c'.1 (c'.2 ∘ k.succAbove)))) Y) = 0 := by
  have hc : ∀ a (y : Fin X.q → X.H), (∀ i, y i ∈ X.cone) → ∀ m ≤ p,
      Φ (extendByZero₂ y) (extendByZero₂ (lab X L a y)) m ∈ X.cone := fun a y hy' =>
    hΦc _ _ (fun n hn => ⟨extendByZero_mem_cone X y hy' n hn, extendByZero_mem_cone X _ (lab_mem_cone X L a y) n hn⟩)
  refine cyc_lin X true z' hz' hq (fun a y v' => shN p p' (ShuffleSummandOnPairs X o P φ a b v' w)
    (Φ (extendByZero₂ y) (extendByZero₂ (lab X L a y))) Y) ?_ ?_
  · intro a y hy' v'
    rw [shuffleSum_congr p p' _ (fun w' => ∑ r, v' r * ShuffleSummandOnPairs X o P φ a b (Pi.single r 1) w w') _ _
      (· ∈ X.cone) (· ∈ X.cone) (hc a y hy') hY
      (fun w' hw' => comparisonCochain_eq_sum_single_left hy o _ _ _ _ w' (fun n hn => hw' n (by omega)))]
    exact shuffleSum_sum_mul Finset.univ p p' v' (fun r => ShuffleSummandOnPairs X o P φ a b (Pi.single r 1) w) _ _
  · intro g a u hu y hy' v'
    beta_reduce
    rw [lab_equivariant X L hL g a u hu y hy']
    simp only [extendByZero_map (X.act g) (act_zero X g)]
    simp only [hΦg]
    rw [shuffleSum_comp_left p p' _ (X.act g)]
    apply shuffleSum_congr _ _ _ _ _ _ (· ∈ X.cone) (· ∈ X.cone) (hc a y hy') hY
    intro w' hw'
    exact comparisonCochain_act_left hy o g u hu a b v' w w' (fun n hn => hw' n (by omega))

theorem alternating_shuffleSum_faces_right_eq_zero (hy : Hy X P φ) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (z : X.SimplexChains X.q') (hz : X.Cycle false z)
    (hq : 0 < X.q') (b : FiniteAdelicGeneralLinear₂ K N) (w : X.δ → ℂ) (Y : ℕ → X.H)
    (Φ : (ℕ → X.H) → (ℕ → X.H) → ℕ → X.H) (p p' : ℕ) (hpp : p + p' = X.q + X.q')
    (hΦg : ∀ (g : GL (Fin N) K) f1 f2,
      Φ (fun n => X.act g (f1 n)) (fun n => X.act g (f2 n)) = fun n => X.act g (Φ f1 f2 n))
    (hΦc : ∀ f1 f2, (∀ n < X.q', f1 n ∈ X.cone ∧ f2 n ∈ X.cone) → ∀ m ≤ p', Φ f1 f2 m ∈ X.cone)
    (hY : ∀ m ≤ p, Y m ∈ X.cone) :
    (z.sum fun c v => ∑ k : Fin (X.q' + 1), (-1 : ℂ) ^ k.val *
      shN p p' (ShuffleSummandOnPairs X o P φ b c.1 w v) Y
        (Φ (extendByZero₂ (c.2 ∘ k.succAbove)) (extendByZero₂ (lab X L c.1 (c.2 ∘ k.succAbove))))) = 0 := by
  have hc : ∀ a (y : Fin X.q' → X.H), (∀ i, y i ∈ X.cone) → ∀ m ≤ p',
      Φ (extendByZero₂ y) (extendByZero₂ (lab X L a y)) m ∈ X.cone := fun a y hy' =>
    hΦc _ _ (fun n hn => ⟨extendByZero_mem_cone X y hy' n hn, extendByZero_mem_cone X _ (lab_mem_cone X L a y) n hn⟩)
  refine cyc_lin X false z hz hq (fun a y v => shN p p' (ShuffleSummandOnPairs X o P φ b a w v)
    Y (Φ (extendByZero₂ y) (extendByZero₂ (lab X L a y)))) ?_ ?_
  · intro a y hy' v
    rw [shuffleSum_congr p p' _ (fun w' => ∑ r, v r * ShuffleSummandOnPairs X o P φ b a w (Pi.single r 1) w') _ _
      (· ∈ X.cone) (· ∈ X.cone) hY (hc a y hy')
      (fun w' hw' => comparisonCochain_eq_sum_single_right hy o _ _ _ _ w' (fun n hn => hw' n (by omega)))]
    exact shuffleSum_sum_mul Finset.univ p p' v (fun r => ShuffleSummandOnPairs X o P φ b a w (Pi.single r 1)) _ _
  · intro g a u hu y hy' v
    beta_reduce
    rw [lab_equivariant X L hL g a u hu y hy']
    simp only [extendByZero_map (X.act g) (act_zero X g)]
    simp only [hΦg]
    rw [shuffleSum_comp_right p p' _ (X.act g)]
    apply shuffleSum_congr _ _ _ _ _ _ (· ∈ X.cone) (· ∈ X.cone) hY (hc a y hy')
    intro w' hw'
    exact comparisonCochain_act_right hy o g u hu b a w v w' (fun n hn => hw' n (by omega))
end

end ArtinGaloisProofs.ComparisonHomotopy
