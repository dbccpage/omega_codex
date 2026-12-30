import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.AdjointKroneckerMatrix

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]

theorem conjugationSpan_mul_mem (N : Submonoid (Matrix m m K)) {x y} (hx : x ∈ conjugationSpan (N : Set (Matrix m m K)))
    (hy : y ∈ conjugationSpan (N : Set (Matrix m m K))) : x * y ∈ conjugationSpan (N : Set (Matrix m m K)) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [conjugationSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨a * b, N.mul_mem ha hb, ?_⟩
  simp only [Matrix.adjugate_mul_distrib, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

theorem conjugationLieAlgebra_lie_mem (N : Submonoid (Matrix m m K)) {X Y} (hX : X ∈ conjugationLieAlgebra (N : Set (Matrix m m K)))
    (hY : Y ∈ conjugationLieAlgebra (N : Set (Matrix m m K))) : X * Y - Y * X ∈ conjugationLieAlgebra (N : Set (Matrix m m K)) := by
  rw [mem_conjugationLieAlgebra_iff_adjoint_mem] at *
  rw [adjointKroneckerMatrix_lie]
  exact Submodule.sub_mem _ (conjugationSpan_mul_mem N hX hY) (conjugationSpan_mul_mem N hY hX)

theorem one_mem_conjugationLieAlgebra (S : Set (Matrix m m K)) : (1 : Matrix m m K) ∈ conjugationLieAlgebra S := by
  rw [mem_conjugationLieAlgebra_iff_adjoint_mem]; simp [adjointKroneckerMatrix]

theorem semilinear_conj_apply (g : RingAut K × GL m K) (a : Matrix m m K) :
    cj g a = (g.2 : Matrix m m K) * a.map g.1 * ((g.2⁻¹ : GL m K) : Matrix m m K) := by
  simp [cj, ConjAct.units_smul_def]

theorem semilinear_conj_mulVec (g : RingAut K × GL m K) (Z : Matrix m m K) (w : m → K) :
    cj g Z *ᵥ (g.2.1 *ᵥ (g.1 ∘ w)) = g.2.1 *ᵥ (g.1 ∘ (Z *ᵥ w)) := by
  have e1 : (g.2⁻¹ : GL m K).1 * g.2.1 = 1 := by simp
  have e2 : Z.map g.1 *ᵥ (g.1 ∘ w) = g.1 ∘ (Z *ᵥ w) := by
    funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  rw [semilinear_conj_apply]
  simp only [Matrix.mulVec_mulVec, mul_assoc, e1, mul_one]
  rw [← Matrix.mulVec_mulVec, e2]

theorem trace_semilinear_conj (g : RingAut K × GL m K) (a : Matrix m m K) : (cj g a).trace = g.1 a.trace := by
  have e1 : (g.2⁻¹ : GL m K).1 * g.2.1 = 1 := by simp
  rw [semilinear_conj_apply, Matrix.trace_mul_cycle, e1, one_mul]
  simp [Matrix.trace, map_sum]

theorem semilinear_conj_algebraMap (g : RingAut K × GL m K) (c : K) :
    cj g (algebraMap K (Matrix m m K) c) = algebraMap K (Matrix m m K) (g.1 c) := by
  have e : (g.2 : Matrix m m K) * ((g.2⁻¹ : GL m K) : Matrix m m K) = 1 := by simp
  have hm : (c • (1 : Matrix m m K)).map g.1 = g.1 c • (1 : Matrix m m K) := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [semilinear_conj_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hm, Matrix.mul_smul,
    mul_one, Matrix.smul_mul, e]

def IsConjugationStable₂ (G : Set (RingAut K × GL m K)) (S : Set (Matrix m m K)) : Prop := ∀ g ∈ G, ∀ a, cj g a ∈ S ↔ a ∈ S

end

end ProPGrothendieck.BigImage₂
