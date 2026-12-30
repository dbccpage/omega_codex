import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Module

theorem invariantSubspaceSplitsEigenvalueSum_holds : InvariantSubspaceSplitsEigenvalueSum := by
  intro k _ G _ m t U W hb ht hinv
  classical
  let ρ : G →* Module.End k (Fin m → k) :=
    { toFun := fun g => Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)
      map_one' := by rw [map_one, Units.val_one, Matrix.toLin'_one]; rfl
      map_mul' := by intro x y; rw [map_mul, Units.val_mul, Matrix.toLin'_mul]; rfl }
  have he : ∀ g, W ≤ W.comap (ρ g) := by
    intro g v hv
    rw [Submodule.mem_comap]
    show Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k) v ∈ W
    rw [Matrix.toLin'_apply]
    exact hinv g v hv
  let ρ₁ : G →* Module.End k W :=
    { toFun := fun g => (ρ g).restrict (he g)
      map_one' := by
        apply LinearMap.ext; intro v; apply Subtype.ext
        simp [LinearMap.restrict_apply]
      map_mul' := by
        intro x y
        apply LinearMap.ext; intro v; apply Subtype.ext
        simp [LinearMap.restrict_apply, map_mul, Module.End.mul_apply] }
  let ρ₂ : G →* Module.End k ((Fin m → k) ⧸ W) :=
    { toFun := fun g => W.mapQ W (ρ g) (he g)
      map_one' := by
        apply Submodule.linearMap_qext
        apply LinearMap.ext; intro v
        simp
      map_mul' := by
        intro x y
        apply Submodule.linearMap_qext
        apply LinearMap.ext; intro v
        simp [map_mul, Module.End.mul_apply] }
  obtain ⟨U₁, hU₁⟩ := exists_matrix_rep_charpoly_eq ρ₁
  obtain ⟨U₂, hU₂⟩ := exists_matrix_rep_charpoly_eq ρ₂
  have hsum := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun] at hsum
  have hlt := Submodule.finrank_lt ht
  rw [Module.finrank_fin_fun] at hlt
  have hpos : 0 < finrank k W := Nat.pos_of_ne_zero (fun h => hb (Submodule.finrank_eq_zero.1 h))
  refine ⟨finrank k W, finrank k ((Fin m → k) ⧸ W), U₁, U₂, hpos, by omega, by omega, fun g => ?_⟩
  unfold tf
  rw [hU₁ g, hU₂ g, ← Matrix.charpoly_toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)]
  change ((ρ g).charpoly.roots.map t).sum =
    (((ρ g).restrict (he g)).charpoly.roots.map t).sum +
      ((W.mapQ W (ρ g) (he g)).charpoly.roots.map t).sum
  rw [charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W (ρ g) (he g),
    Polynomial.roots_mul (((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero),
    Multiset.map_add, Multiset.sum_add]

end GreenBrauerCharacters
end G
end PadicSections
