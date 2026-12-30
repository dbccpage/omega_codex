import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

def ConfConjugate (τ : ℂ ≃+* ℂ) {I : Type} (a : PlaneConfiguration I) : PlaneConfiguration I :=
  ⟨fun i => τ (a.1 i), τ.injective.comp a.2⟩

theorem mor_moduliFunctionAlgebra_forget {I J : Type} (j : J ↪ I) : Mor (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra J) (fg j) := by
  intro f hf
  let φ : C(M J, ℂ) →ₐ[ℂ] C(M I, ℂ) := ContinuousMap.compRightAlgHom ℂ ℂ (fg j)
  change φ f ∈ ModuliFunctionAlgebra I
  have hle : (ModuliFunctionAlgebra J).map φ ≤ ModuliFunctionAlgebra I := by
    rw [ModuliFunctionAlgebra, AlgHom.map_adjoin]
    apply Algebra.adjoin_le
    rintro _ ⟨g, ⟨i, i', k, l, hkl, hg⟩, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨j i, j i', j k, j l, fun h => hkl (j.injective h), fun a => hg (forgetConfiguration j a)⟩
  exact hle ⟨f, hf, rfl⟩

def PuncturedLineCoordinate (S : Set ℂ) : C(Lf S, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

theorem puncturedLineCoordinate_mem (S : Set ℂ) : PuncturedLineCoordinate S ∈ LineFunctionAlgebra S := by
  unfold LineFunctionAlgebra
  apply Algebra.subset_adjoin
  exact Or.inl fun _ => rfl

theorem confConj_pol (S : Set ℂ) (h : Polynomial ℂ) :
    Polynomial.aeval (R := ℂ) (PuncturedLineCoordinate S) h ∈ LineFunctionAlgebra S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (puncturedLineCoordinate_mem S))
    (Polynomial.aeval_mem_adjoin_singleton ℂ _)

theorem aeval_line_coord_apply (S : Set ℂ) (h : Polynomial ℂ) (z : Lf S) :
    Polynomial.aeval (R := ℂ) (PuncturedLineCoordinate S) h z = h.eval z.1 :=
  Polynomial.aeval_continuousMap_apply h (PuncturedLineCoordinate S) z

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
