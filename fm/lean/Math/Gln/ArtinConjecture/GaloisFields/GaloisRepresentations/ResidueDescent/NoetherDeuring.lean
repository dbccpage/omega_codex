import Mathlib
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.NoetherDeuringDescent

theorem repr_sum_mul {K L κ : Type} [Field K] [Field L] [Algebra K L] (b : Module.Basis κ K L) {n : ℕ}
    (v : Fin n → L) (w : Fin n → K) (t : κ) :
    b.repr (∑ d, v d * algebraMap K L (w d)) t = ∑ d, b.repr (v d) t * w d := by
  have : (∑ d, v d * algebraMap K L (w d)) = ∑ d, w d • v d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.smul_def, mul_comm]
  rw [this, map_sum]
  simp [Finsupp.coe_finset_sum, Finset.sum_apply, mul_comm]

theorem repr_sum_mul' {K L κ : Type} [Field K] [Field L] [Algebra K L] (b : Module.Basis κ K L) {n : ℕ}
    (v : Fin n → L) (w : Fin n → K) (t : κ) :
    b.repr (∑ d, algebraMap K L (w d) * v d) t = ∑ d, w d * b.repr (v d) t := by
  have : (∑ d, algebraMap K L (w d) * v d) = ∑ d, w d • v d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Algebra.smul_def]
  rw [this, map_sum]
  simp [Finsupp.coe_finset_sum, Finset.sum_apply]

theorem nd {K L : Type} [Field K] [Infinite K] [Field L] [Algebra K L] {ι : Type} {n : ℕ}
    (M N : ι → Matrix (Fin n) (Fin n) K) (Y : Matrix (Fin n) (Fin n) L) (hY : Y.det ≠ 0)
    (h : ∀ i, Y * (M i).map (algebraMap K L) = (N i).map (algebraMap K L) * Y) :
    ∃ X : Matrix (Fin n) (Fin n) K, X.det ≠ 0 ∧ ∀ i, X * M i = N i * X := by
  classical
  let b := Module.Free.chooseBasis K L
  let Z : Module.Free.ChooseBasisIndex K L → Matrix (Fin n) (Fin n) K :=
    fun t => Matrix.of fun a c => b.repr (Y a c) t
  have hZ : ∀ t i, Z t * M i = N i * Z t := by
    intro t i; ext a c
    have := congrArg (fun m : Matrix (Fin n) (Fin n) L => b.repr (m a c) t) (h i)
    simp only [Matrix.mul_apply, Matrix.map_apply] at this
    rw [repr_sum_mul, repr_sum_mul'] at this
    simpa [Matrix.mul_apply, Z] using this
  let s : Finset (Module.Free.ChooseBasisIndex K L) :=
    Finset.univ.biUnion fun a => Finset.univ.biUnion fun c => (b.repr (Y a c)).support
  have hYs : ∀ a c, Y a c = ∑ t ∈ s, algebraMap K L (Z t a c) * b t := by
    intro a c
    conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (s := s)]
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp [Z, Algebra.smul_def]
    · intro t ht
      simp only [s, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨a, c, ht⟩
    · intro t _; simp
  let P : MvPolynomial (Module.Free.ChooseBasisIndex K L) K :=
    (Matrix.of fun a c => ∑ t ∈ s, MvPolynomial.C (Z t a c) * MvPolynomial.X t).det
  have hP : P ≠ 0 := by
    intro h0
    apply hY
    have h1 : MvPolynomial.aeval (fun t => b t) P = 0 := by rw [h0, map_zero]
    rw [← h1]
    simp only [P]
    rw [AlgHom.map_det]
    congr 1
    ext a c
    simp [hYs a c]
  have : ∃ e, MvPolynomial.eval e P ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hP (MvPolynomial.funext fun e => by simpa using hc e)
  obtain ⟨e, he⟩ := this
  refine ⟨∑ t ∈ s, e t • Z t, ?_, ?_⟩
  · intro h0; apply he
    simp only [P]
    rw [RingHom.map_det]
    rw [← h0]
    congr 1
    ext a c
    simp [Matrix.sum_apply, mul_comm]
  · intro i
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hZ]

end ArtinGaloisProofs.NoetherDeuringDescent
