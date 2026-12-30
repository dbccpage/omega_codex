import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.Statement

namespace PadicSections
namespace G
namespace KernelPowerRank

open Polynomial Module

theorem rank_pow_eq {F : Type} [Field F] {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    (B ^ k).rank = Module.finrank F (LinearMap.range ((Matrix.toLinAlgEquiv' B) ^ k)) := by
  rw [← map_pow, Matrix.rank]
  rfl

theorem finrank_ker_pow {F : Type} [Field F] {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (k : ℕ) :
    Module.finrank F (LinearMap.ker ((Matrix.toLinAlgEquiv' B) ^ k)) = n - (B ^ k).rank := by
  have := LinearMap.finrank_range_add_finrank_ker ((Matrix.toLinAlgEquiv' B) ^ k)
  rw [rank_pow_eq, Module.finrank_fin_fun] at *
  omega

theorem mult_eq {F : Type} [Field F] {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (rh : ℕ)
    (h : ∀ i, 1 ≤ i → (B ^ i).rank = rh) :
    B.charpoly.rootMultiplicity 0 = n - rh := by
  set φ : Module.End F (Fin n → F) := Matrix.toLinAlgEquiv' B with hφ
  have hc : φ.charpoly = B.charpoly := Matrix.charpoly_toLin' B
  rw [← hc, ← LinearMap.finrank_maxGenEigenspace_eq]
  have h1 : φ.maxGenEigenspace 0 = φ.genEigenspace 0 ((n + 1 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun]
      exact (φ.genEigenspace 0).monotone (by exact_mod_cast Nat.le_succ n)
    · exact Module.End.genEigenspace_le_maximal φ 0 _
  have h2 : φ.genEigenspace 0 ((n + 1 : ℕ) : ℕ∞) = LinearMap.ker (φ ^ (n + 1)) := by
    rw [Module.End.genEigenspace_nat]; simp
  rw [h1, h2, finrank_ker_pow, h (n + 1) (by omega)]

end KernelPowerRank

namespace RankAndEquidistribution

theorem e2_holds : E2 := by
  intro F _ n B rh h
  obtain ⟨g, hg, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    B.charpoly (Matrix.charpoly_monic B).ne_zero 0
  refine ⟨g, ?_, ?_⟩
  · rw [hg, KernelPowerRank.mult_eq B rh h]; simp
  · intro h0
    apply hnd
    rw [Polynomial.dvd_iff_isRoot]
    exact h0

end RankAndEquidistribution
end G
end PadicSections
