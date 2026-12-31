import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.KernelFrame
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation

namespace ArtinSoluble.Bundle

open Matrix IsLocalRing KernelFrame

variable {A R I ν m n σ : Type} [CommRing A] [CommRing R] [Algebra A R]

def comb [Fintype σ] (h : σ → I → ν → R) {M : Type} [AddCommGroup M] [Module R M] : (σ → M) →ₗ[R] I → ν → M where
  toFun x t i := ∑ j, h j t i • x j
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' r x := by ext; simp [Finset.smul_sum, smul_comm r]

theorem comb_apply [Fintype σ] (h : σ → I → ν → R) {M : Type} [AddCommGroup M] [Module R M] (x : σ → M) (t i) :
    comb h x t i = ∑ j, h j t i • x j := rfl

theorem comb_algebra [Fintype σ] (h : σ → I → ν → R) {R' : Type} [CommRing R'] [Algebra R R'] (x : σ → R') :
    comb h x = ∑ j, x j • fun t i => algebraMap R R' (h j t i) := by
  ext t i; simp [comb_apply, Algebra.smul_def, mul_comm]

theorem comb_self [Fintype σ] (h : σ → I → ν → R) (x : σ → R) : comb h x = ∑ j, x j • h j := comb_algebra h x

theorem exists_homotopy {k : Type} [Field k] [Fintype m] [Fintype n] [Fintype σ] [DecidableEq n] (π : R →+* k)
    [IsLocalHom π] (D : Matrix m n R) (N : Matrix n σ R) (h0 : D * N = 0)
    (h : ∀ v, D.map π *ᵥ v = 0 → ∃ u, N.map π *ᵥ u = v) :
    ∃ (C : Matrix n m R) (L : Matrix σ n R), C * D + N * L = 1 := by
  classical
  obtain ⟨J, a, ha, hs, hl⟩ := exists_linearIndependent' k (N.map π).col
  have := Fintype.ofInjective a ha
  let N' := N.submatrix id a
  have hN : N' = N * (1 : Matrix σ σ R).submatrix id a := by ext i j; simp [N', mul_apply, one_apply]
  obtain ⟨L, hL⟩ := exists_left_inv π N' fun v hv =>
    (mulVec_injective_iff (M := N'.map π)).2 hl (by simpa using hv)
  obtain ⟨X, hX⟩ := exists_left_inv π (fromRows D L) fun v hv => by
    have h1 : D.map π *ᵥ v = 0 := funext fun i => congrFun hv (.inl i)
    have h2 : L.map π *ᵥ v = 0 := funext fun i => congrFun hv (.inr i)
    obtain ⟨u, rfl⟩ : v ∈ LinearMap.range (N'.map π).mulVecLin := by
      rw [range_mulVecLin]; exact hs.ge (by rw [← range_mulVecLin]; exact h v h1)
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, hL] at h2
    simp at h2; simp [h2]
  rw [← fromCols_toCols X, fromCols_mul_fromRows] at hX
  have h1 : D * N' = 0 := by rw [hN, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
  have h2 : X.toCols₂ = N' := by
    simpa [Matrix.add_mul, Matrix.mul_assoc, h1, hL] using congrArg (· * N') hX
  exact ⟨X.toCols₁, (1 : Matrix σ σ R).submatrix id a * L, by rw [← Matrix.mul_assoc, ← hN, ← h2, hX]⟩

theorem span_of_residual [Fintype m] [Fintype n] [Fintype σ] {F : Families A R I ν} {D : Matrix m n R}
    {u : I → Matrix ν n R} (P : Presents F D u) (k : Type) [Field k] [Algebra R k] [Module A k] [IsScalarTower A R k]
    [IsLocalHom (algebraMap R k)] (h : σ → I → ν → R) (hh : ∀ j, h j ∈ F R)
    (hk : ∀ y ∈ F k, ∃ x, comb h x = y) (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    (y : I → ν → M) : y ∈ F M ↔ ∃ x, comb h x = y := by
  classical
  choose c hc hu using fun j => (P R).surjOn (hh j)
  let N : Matrix n σ R := Matrix.of fun i j => c j i
  have h0 : D * N = 0 := by ext i j; exact congrFun (hc j) i
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : σ → M),
      mvec D (mvec N x) = 0 ∧ comb h x = fun t => mvec (u t) (mvec N x) := by
    intro M _ _ x
    simp only [← matVec_mul, h0]
    refine ⟨by ext; simp [mvec], ?_⟩
    ext t i
    simp only [comb_apply, ← hu]; rfl
  have e : ∀ {a b : Type} [Fintype b] (X : Matrix a b R) (v : b → k), X.map (algebraMap R k) *ᵥ v = mvec X v := by
    intros; ext; simp [mvec, mulVec, dotProduct, Algebra.smul_def]
  obtain ⟨C, L, hCL⟩ := exists_homotopy (algebraMap R k) D N h0 fun v hv => by
    rw [e] at hv
    obtain ⟨x, hx⟩ := hk _ ((P k).mapsTo hv)
    exact ⟨x, (e _ _).trans ((P k).injOn (key k x).1 hv ((key k x).2.symm.trans hx))⟩
  constructor
  · intro hy
    obtain ⟨v, hv, rfl⟩ := (P M).surjOn hy
    have h1 : mvec (C * D + N * L) v = mvec (C * D) v + mvec (N * L) v := by
      ext; simp [mvec, add_smul, Finset.sum_add_distrib]
    rw [hCL, matVec_one, matVec_mul, matVec_mul, show mvec D v = 0 from hv, ← matVecLin_apply C, map_zero, zero_add] at h1
    exact ⟨mvec L v, by rw [(key M _).2, ← h1]⟩
  · rintro ⟨x, rfl⟩
    rw [(key M x).2]; exact (P M).mapsTo (key M x).1

end ArtinSoluble.Bundle
