import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.AnalyticFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.GenericLimitForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.InducedUnramified
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]
namespace Germ
open Polynomial Ultra

theorem exists_units {k : Type} [Field k] [IsAlgClosed k] : ∀ (n) (H : Polynomial k), H.natDegree = n → H.coeff 0 = 1 →
    ∃ a : Fin n → kˣ, H = ∏ i, (1 - C (a i).1 * .X)
  | 0, H, d, o => ⟨1, by rw [eq_C_of_natDegree_eq_zero d, o]; simp⟩
  | n + 1, H, d, o => by
    obtain ⟨x, r⟩ := IsAlgClosed.exists_root H (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    have x0 : x ≠ 0 := by rintro rfl; simp [← coeff_zero_eq_eval_zero, o] at r
    obtain ⟨Q, rfl⟩ : 1 - C x⁻¹ * .X ∣ H := .trans ⟨-C x, by
      have : C x⁻¹ * C x = 1 := by rw [← C_mul, inv_mul_cancel₀ x0, C_1]
      linear_combination -Polynomial.X * this⟩ (dvd_iff_isRoot.2 r)
    have ne := mul_ne_zero_iff.1 (ne_zero_of_natDegree_gt d.ge)
    rw [natDegree_mul ne.1 ne.2, (Par.lin (inv_ne_zero x0)).1] at d
    obtain ⟨a, rfl⟩ := exists_units n Q (by omega) (by simpa using o)
    exact ⟨Fin.cons (.mk0 x⁻¹ (by simpa)) a, by simp [Fin.prod_univ_succ]⟩

theorem ord_p (K : PField p) [FiniteDimensional ℚ_[p] K] : ∃ n : ℕ, Par.ord (Values.pUnit K) = (n + 1 : ℕ) := by
  have h := Par.valuation_norm (Values.pUnit K)
  rw [show (Values.pUnit K).1 = algebraMap ℚ_[p] K p from (map_natCast _ _).symm, Algebra.norm_algebraMap, Padic.valuation_pow, Padic.valuation_p, mul_one] at h
  exact Int.eq_succ_of_zero_lt (pos_of_mul_pos_right ((Nat.cast_pos.2 Module.finrank_pos).trans_eq h) (Nat.cast_nonneg _))

end Germ
end ArtinSoluble.L.Multivectors
