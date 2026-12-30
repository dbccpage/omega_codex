import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.ConjugationLieAlgebra

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]

theorem eq_zero_of_irreducible_of_stable_of_kills_vector (G : Set (RingAut K × GL m K)) (hIr : IsSemilinearIrreducible G) (S : Set (Matrix m m K)) (hS : IsConjugationStable₂ G S)
    (v : m → K) (hv : v ≠ 0) (hSv : ∀ a ∈ S, a *ᵥ v = 0) : ∀ a ∈ S, a = 0 := by
  let W : Submodule K (m → K) :=
    { carrier := {w | ∀ a ∈ S, a *ᵥ w = 0}
      add_mem' := fun {x y} hx hy a ha => by rw [Matrix.mulVec_add, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => Matrix.mulVec_zero a
      smul_mem' := fun c x hx a ha => by rw [Matrix.mulVec_smul, hx a ha, smul_zero] }
  have hW : ∀ g ∈ G, ∀ w ∈ W, g.2.1 *ᵥ (g.1 ∘ w) ∈ W := by
    intro g hg w hw
    have hw' : ∀ a ∈ S, a *ᵥ w = 0 := hw
    show ∀ a ∈ S, a *ᵥ (g.2.1 *ᵥ (g.1 ∘ w)) = 0
    intro a ha
    have hb' : (cj g).symm a ∈ S := (hS g hg _).1 (by rw [RingEquiv.apply_symm_apply]; exact ha)
    have h0 : (g.1 ∘ (0 : m → K)) = 0 := by funext i; simp
    rw [← (cj g).apply_symm_apply a, semilinear_conj_mulVec, hw' _ hb', h0, Matrix.mulVec_zero]
  rcases hIr W hW with h | h
  · have hvW : v ∈ W := hSv
    rw [h] at hvW
    exact absurd ((Submodule.mem_bot K).1 hvW) hv
  · intro a ha
    ext i j
    have hw : (Pi.single j (1 : K) : m → K) ∈ W := by rw [h]; exact Submodule.mem_top
    have hw' : ∀ a ∈ S, a *ᵥ (Pi.single j (1 : K)) = 0 := hw
    have := congrFun (hw' a ha) i
    simpa [Matrix.mulVec_single] using this
theorem isConjugationStable_trace_radical (G : Set (RingAut K × GL m K)) (M : Set (Matrix m m K)) (hM : IsConjugationStable₂ G M) :
    IsConjugationStable₂ G {X | X ∈ M ∧ ∀ Y ∈ M, (X * Y).trace = 0} := by
  intro g hg X
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(hM g hg X).1 h1, fun Y hY => ?_⟩
    have := h2 (cj g Y) ((hM g hg Y).2 hY)
    rw [← map_mul, trace_semilinear_conj] at this
    exact g.1.injective (by rw [this, map_zero])
  · rintro ⟨h1, h2⟩
    refine ⟨(hM g hg X).2 h1, fun Y hY => ?_⟩
    have hY' : (cj g).symm Y ∈ M := (hM g hg _).1 (by rw [RingEquiv.apply_symm_apply]; exact hY)
    have := h2 _ hY'
    rw [← (cj g).apply_symm_apply Y, ← map_mul, trace_semilinear_conj, this, map_zero]

theorem adjugate_conj_of_inverse {P Q : Matrix m m K} (hPQ : P * Q = 1) (hQP : Q * P = 1) (b : Matrix m m K) :
    (P * b * Q).adjugate = P * b.adjugate * Q := by
  have hQ : Q.adjugate = Q.det • P := by
    calc Q.adjugate = Q.adjugate * (Q * P) := by rw [hQP, mul_one]
      _ = Q.det • P := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hP : P.adjugate = P.det • Q := by
    calc P.adjugate = P.adjugate * (P * Q) := by rw [hPQ, mul_one]
      _ = P.det • Q := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hd : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hQ, hP]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hd, one_smul, mul_assoc]

theorem kronecker_map_ringEquiv (f : K ≃+* K) (A B : Matrix m m K) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp

end

end ProPGrothendieck.BigImage₂
