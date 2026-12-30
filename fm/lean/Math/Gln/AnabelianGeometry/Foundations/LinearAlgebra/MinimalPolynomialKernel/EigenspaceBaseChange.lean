import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Statements
noncomputable section
open Polynomial IntermediateField

namespace PadicSections.G.LtL_CNF

variable {F L : Type} [Field F] [Field L] [Algebra F L] {n : ℕ}

theorem toLin_map_algebraMap_comp (A : Matrix (Fin n) (Fin n) F) (w : Fin n → F) :
    Matrix.toLin' (A.map (algebraMap F L)) (algebraMap F L ∘ w) =
      algebraMap F L ∘ Matrix.toLin' A w := by
  funext i
  simp only [Matrix.toLin'_apply, Function.comp_apply]
  exact (RingHom.map_mulVec _ _ _ _).symm

theorem toLin_map_pow_algebraMap_comp (A : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (k : ℕ) :
    (Matrix.toLin' (A.map (algebraMap F L)) ^ k) (algebraMap F L ∘ w) =
      algebraMap F L ∘ (Matrix.toLin' A ^ k) w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, toLin_map_algebraMap_comp]

theorem aeval_toLin_map_algebraMap_comp (A : Matrix (Fin n) (Fin n) F) (p : F[X]) (w : Fin n → F) :
    aeval (Matrix.toLin' (A.map (algebraMap F L))) p (algebraMap F L ∘ w) =
      algebraMap F L ∘ aeval (Matrix.toLin' A) p w := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
    funext i; simp
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, toLin_map_pow_algebraMap_comp,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    funext i; simp [Algebra.smul_def]

theorem finrank_eigenspace_le_baseChange {K : Type} [Field K] [Algebra K L] (B : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' B) μ) ≤
      Module.finrank L (Module.End.eigenspace (Matrix.toLin' (B.map (algebraMap K L)))
        (algebraMap K L μ)) := by
  set E := Module.End.eigenspace (Matrix.toLin' B) μ
  set E' := Module.End.eigenspace (Matrix.toLin' (B.map (algebraMap K L))) (algebraMap K L μ)
  let b := Module.finBasis K E
  have hli : LinearIndependent K (fun j => ((b j : E) : Fin n → K)) :=
    b.linearIndependent.map' E.subtype (Submodule.ker_subtype E)
  have hli' : LinearIndependent L (fun j => algebraMap K L ∘ ((b j : E) : Fin n → K)) :=
    linearIndependent_algebraMap_comp_iff.mpr hli
  have hmem : ∀ j, algebraMap K L ∘ ((b j : E) : Fin n → K) ∈ E' := by
    intro j
    have h := (b j).2
    rw [Module.End.mem_eigenspace_iff] at h ⊢
    rw [toLin_map_algebraMap_comp, h]
    funext i; simp [Algebra.smul_def]
  let w : Fin (Module.finrank K E) → E' := fun j => ⟨_, hmem j⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp E'.subtype hli'
  simpa using hw.fintype_card_le_finrank

end PadicSections.G.LtL_CNF
