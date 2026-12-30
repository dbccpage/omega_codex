import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.QuotientHomomorphisms

namespace AbsoluteGrothendieck.UniformWeights.NormMap₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F]

def nr_of {n : ℕ} (ℓ : Fin n → F → ℤ_[p]) (v : Fin n → ℤ_[p]) : F → ℤ_[p] :=
  fun y => ∑ i, v i * ℓ i y

theorem nr_of_hom {W N : Subgroup F} {n : ℕ} {ℓ : Fin n → F → ℤ_[p]} (hℓ : ∀ i, IsContinuousHomKilling p W N (ℓ i))
    (v : Fin n → ℤ_[p]) : IsContinuousHomKilling p W N (nr_of p ℓ v) := by
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, fun y hy => ?_⟩
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hℓ i).1.1
  · simp only [nr_of, (hℓ _).1.2 y hy z hz, mul_add, Finset.sum_add_distrib]
  · simp [nr_of, (hℓ _).2 y hy]

theorem nr_of_E {n : ℕ} {ℓ : Fin n → F → ℤ_[p]} {E : Fin n → F}
    (hE : ∀ i j, ℓ i (E j) = if j = i then 1 else 0) (v : Fin n → ℤ_[p]) (j : Fin n) :
    nr_of p ℓ v (E j) = v j := by
  simp [nr_of, hE]

theorem nr_of_sum {n : ℕ} (ℓ : Fin n → F → ℤ_[p]) (s : Finset ℕ) (v : ℕ → Fin n → ℤ_[p]) (y : F) :
    ∑ k ∈ s, nr_of p ℓ (v k) y = nr_of p ℓ (∑ k ∈ s, v k) y := by
  simp only [nr_of, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem nr_of_smul {n : ℕ} (ℓ : Fin n → F → ℤ_[p]) (c : ℤ_[p]) (v : Fin n → ℤ_[p]) (y : F) :
    nr_of p ℓ (c • v) y = c * nr_of p ℓ v y := by
  simp only [nr_of, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def nr_Ext (W N : Subgroup F) {n : ℕ} (E : Fin n → F) : Prop :=
  ∀ l l' : F → ℤ_[p], IsContinuousHomKilling p W N l → IsContinuousHomKilling p W N l' → (∀ j, l (E j) = l' (E j)) →
    ∀ y ∈ W, l y = l' y

theorem nr_rep {W N : Subgroup F} {n : ℕ} {ℓ : Fin n → F → ℤ_[p]} {E : Fin n → F}
    (hℓ : ∀ i, IsContinuousHomKilling p W N (ℓ i)) (hE : ∀ i j, ℓ i (E j) = if j = i then 1 else 0)
    (hX : nr_Ext p W N E) {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) :
    ∀ y ∈ W, l y = nr_of p ℓ (fun j => l (E j)) y :=
  hX _ _ hl (nr_of_hom p hℓ _) fun j => (nr_of_E p hE (fun j => l (E j)) j).symm

def conjPullback (t : F) (l : F → ℤ_[p]) : F → ℤ_[p] := fun y => l (t * y * t⁻¹)

theorem isContinuousHomKilling_conjPullback [IsTopologicalGroup F] {W N : Subgroup F} {t : F} (hWt : ∀ y ∈ W, t * y * t⁻¹ ∈ W)
    (hNt : ∀ y ∈ N, t * y * t⁻¹ ∈ N) {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) : IsContinuousHomKilling p W N (conjPullback p t l) := by
  refine ⟨⟨?_, fun y hy z hz => ?_⟩, fun y hy => hl.2 _ (hNt y hy)⟩
  · exact hl.1.1.comp (by fun_prop : Continuous fun y : F => t * y * t⁻¹).continuousOn
      (fun y hy => hWt y hy)
  · simp only [conjPullback]
    rw [show t * (y * z) * t⁻¹ = (t * y * t⁻¹) * (t * z * t⁻¹) by group]
    exact hl.1.2 _ (hWt y hy) _ (hWt z hz)

def nr_X {n : ℕ} (ℓ : Fin n → F → ℤ_[p]) (E : Fin n → F) (x : F) : Module.End ℤ_[p] (Fin n → ℤ_[p]) :=
  Matrix.mulVecLin (Matrix.of fun j i => ℓ i (x * E j * x⁻¹))

theorem nr_X_apply {n : ℕ} (ℓ : Fin n → F → ℤ_[p]) (E : Fin n → F) (x : F) (v : Fin n → ℤ_[p])
    (j : Fin n) : nr_X p ℓ E x v j = nr_of p ℓ v (x * E j * x⁻¹) := by
  simp [nr_X, Matrix.mulVec, dotProduct, nr_of, mul_comm]

variable [IsTopologicalGroup F] {W N : Subgroup F} {n : ℕ} {ℓ : Fin n → F → ℤ_[p]} {E : Fin n → F}
  (hℓ : ∀ i, IsContinuousHomKilling p W N (ℓ i)) (hE : ∀ i j, ℓ i (E j) = if j = i then 1 else 0)
  (hX : nr_Ext p W N E) (hEW : ∀ j, E j ∈ W) {x : F}
  (hW : ∀ k : ℕ, ∀ y ∈ W, x ^ k * y * (x ^ k)⁻¹ ∈ W) (hN : ∀ k : ℕ, ∀ y ∈ N, x ^ k * y * (x ^ k)⁻¹ ∈ N)
include hℓ hE hX hEW hW hN

theorem conjOperator_coordinates {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) :
    nr_X p ℓ E x (fun j => l (E j)) = fun j => conjPullback p x l (E j) := by
  funext j
  rw [nr_X_apply, conjPullback]
  have h1 : x * E j * x⁻¹ ∈ W := by have := hW 1 _ (hEW j); simpa using this
  exact (nr_rep p hℓ hE hX hl _ h1).symm

theorem conjOperator_pow_coordinates (k : ℕ) {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) :
    (nr_X p ℓ E x ^ k) (fun j => l (E j)) = fun j => conjPullback p (x ^ k) l (E j) := by
  induction k with
  | zero => funext j; simp [conjPullback]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih,
      conjOperator_coordinates p hℓ hE hX hEW hW hN (isContinuousHomKilling_conjPullback p (hW k) (hN k) hl)]
    funext j
    simp only [conjPullback]
    congr 1
    rw [pow_succ]
    group

theorem nr_X_pow_p (hxp : x ^ p ∈ W) : nr_X p ℓ E x ^ p = 1 := by
  apply LinearMap.ext
  intro v
  have hv : v = fun j => nr_of p ℓ v (E j) := funext fun j => (nr_of_E p hE v j).symm
  have hl := nr_of_hom p hℓ v
  rw [hv, conjOperator_pow_coordinates p hℓ hE hX hEW hW hN p hl, Module.End.one_apply]
  funext j
  simp only [conjPullback]
  rw [hl.1.2 _ (W.mul_mem hxp (hEW j)) _ (W.inv_mem hxp), hl.1.2 _ hxp _ (hEW j),
    isHom_map_inv₃ p hl.1 hxp]
  ring

end
end AbsoluteGrothendieck.UniformWeights.NormMap₂
