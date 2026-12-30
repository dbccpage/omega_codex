import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

theorem commGroupInvariantLine_holds : CommGroupInvariantLine := by
  intro k _ _ G _ m U hc
  classical
  by_cases hm : m ≤ 1
  · exact Or.inl hm
  right
  have hinv : ∀ g v, ((U g).1 : Matrix (Fin m) (Fin m) k) *ᵥ v =
      Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k) v := fun g v => (Matrix.toLin'_apply _ _).symm
  have hcomm : ∀ g h v, Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)
      (Matrix.toLin' ((U h).1 : Matrix (Fin m) (Fin m) k) v) =
      Matrix.toLin' ((U h).1 : Matrix (Fin m) (Fin m) k)
      (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k) v) := by
    intro g h v
    have e : U g * U h = U h * U g := by rw [← map_mul, ← map_mul, hc]
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, ← Units.val_mul, e]
  by_cases hs : ∃ g, ∀ μ : k, Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k) ≠ μ • 1
  · obtain ⟨g, hg⟩ := hs
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k))
    refine ⟨Module.End.eigenspace (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)) μ,
      Module.End.hasEigenvalue_iff.1 hμ, ?_, ?_⟩
    · intro htop
      apply hg μ
      apply LinearMap.ext
      intro v
      have hv : v ∈ Module.End.eigenspace (Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)) μ := by
        rw [htop]; exact Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hv
      simpa using hv
    · intro h v hv
      rw [hinv]
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [hcomm g h v, hv, map_smul]
  · push Not at hs
    have h0 : 0 < m := by omega
    have h1 : 1 < m := by omega
    refine ⟨k ∙ (Pi.single (⟨0, h0⟩ : Fin m) (1 : k) : Fin m → k), ?_, ?_, ?_⟩
    · intro hb
      rw [Submodule.span_singleton_eq_bot] at hb
      have := congrFun hb ⟨0, h0⟩
      simp at this
    · intro ht
      have hm1 : (Pi.single (⟨1, h1⟩ : Fin m) (1 : k) : Fin m → k) ∈ k ∙ (Pi.single (⟨0, h0⟩ : Fin m) (1 : k) : Fin m → k) := by
        rw [ht]; exact Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hm1
      have := congrFun ha ⟨1, h1⟩
      simp at this
    · intro g v hv
      obtain ⟨μ, hμ⟩ := hs g
      rw [hinv, hμ]
      simpa using Submodule.smul_mem _ μ hv

end GreenBrauerCharacters
end G
end PadicSections
