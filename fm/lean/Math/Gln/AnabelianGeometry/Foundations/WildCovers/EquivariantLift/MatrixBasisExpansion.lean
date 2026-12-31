import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlaceGaloisData
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.DeckTransformation
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.EigenvalueProjection

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

section EquivariantScalarExtension
variable {p : ℕ} [Fact p.Prime] {g : ℕ}

theorem vectorScalarExt_map_smul (c : ℤ_[p]) (u : Fin g × Bool → ℤ_[p]) :
    L9_ext (c • u) = L9_toΩ c • L9_ext u := by
  funext i; simp [L9_ext]

theorem vectorScalarExt_zero : L9_ext (0 : Fin g × Bool → ℤ_[p]) = 0 := by
  funext i; simp [L9_ext]

theorem vectorScalarExt_sum {α : Type} (s : Finset α) (f : α → Fin g × Bool → ℤ_[p]) :
    L9_ext (∑ a ∈ s, f a) = ∑ a ∈ s, L9_ext (f a) := by
  funext i; simp [L9_ext, map_sum]

theorem matrixScalarExt_mulVec_vectorScalarExt (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (u : Fin g × Bool → ℤ_[p]) : PadicAlgClMatrix M *ᵥ L9_ext u = L9_ext (M *ᵥ u) := by
  funext i; simp [L9_ext, PadicAlgClMatrix, Matrix.mulVec, dotProduct, map_sum]

theorem matrixScalarExt_map_mul (M N : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) :
    PadicAlgClMatrix (M * N) = PadicAlgClMatrix M * PadicAlgClMatrix N :=
  map_mul (RingHom.mapMatrix (L9_toΩ (p := p))) M N

theorem extM_pow (M : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (k : ℕ) :
    PadicAlgClMatrix (M ^ k) = PadicAlgClMatrix M ^ k :=
  map_pow (RingHom.mapMatrix (L9_toΩ (p := p))) M k

theorem matrixScalarExt_one :
    PadicAlgClMatrix (1 : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) = 1 :=
  map_one (RingHom.mapMatrix (L9_toΩ (p := p)))

theorem extM_single (a b : Fin g × Bool) :
    PadicAlgClMatrix (Matrix.single a b (1 : ℤ_[p])) = Matrix.single a b 1 := by
  unfold PadicAlgClMatrix; rw [Matrix.map_single, map_one]

theorem prim_ext {q m : ℕ} {Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]}
    {u : Fin g × Bool → ℤ_[p]} (h : MemPrimitivePart q m Dt u) :
    ∑ i ∈ Finset.range q, PadicAlgClMatrix Dt ^ (i * q ^ (m - 1)) *ᵥ L9_ext u = 0 := by
  have h1 : L9_ext (∑ i ∈ Finset.range q, (Dt ^ (i * q ^ (m - 1))) *ᵥ u) = 0 := by
    unfold MemPrimitivePart at h
    rw [h, vectorScalarExt_zero]
  rw [vectorScalarExt_sum] at h1
  simp_rw [← matrixScalarExt_mulVec_vectorScalarExt, extM_pow] at h1
  exact h1

end EquivariantScalarExtension

theorem Phi_exp {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Type} [AddCommGroup M] [Module R M] (Φ : Matrix ι ι R →ₗ[R] M) (X : Matrix ι ι R) :
    Φ X = ∑ a, ∑ b, X a b • Φ (Matrix.single a b 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

end Y
end PadicSections
