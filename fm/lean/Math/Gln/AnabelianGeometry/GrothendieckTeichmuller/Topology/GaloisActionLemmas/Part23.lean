import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def EvalPointOfSubalgebra (O : Subalgebra ℂ C(X, ℂ)) (x : X) : NonPolarizableAndCovers.Pts O :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).comp O.val

theorem evalPointOfSubalgebra_apply (O : Subalgebra ℂ C(X, ℂ)) (x : X) (a : O) :
    (EvalPointOfSubalgebra O x).hom a = a.1 x := rfl

theorem evalPointOfSubalgebra_emb (O : Subalgebra ℂ C(X, ℂ)) (h : Emb (O : Set C(X, ℂ))) :
    Topology.IsEmbedding (EvalPointOfSubalgebra O) := by
  have hj : Topology.IsEmbedding (fun (φ : NonPolarizableAndCovers.Pts O) (a : O) => φ.hom a) :=
    ⟨⟨rfl⟩, fun φ ψ h => AlgHom.ext fun a => congrFun h a⟩
  have hc : (fun (φ : NonPolarizableAndCovers.Pts O) (a : O) => φ.hom a) ∘ EvalPointOfSubalgebra O =
      fun (x : X) (f : (O : Set C(X, ℂ))) => f.1 x := rfl
  refine ⟨(Topology.IsInducing.of_comp_iff hj.isInducing).1 (hc ▸ h.isInducing), ?_⟩
  intro x y hxy
  apply h.injective
  funext f
  exact congrArg (fun φ : NonPolarizableAndCovers.Pts O => φ.hom f) hxy

theorem evalPointOfSubalgebra_surj (O : Subalgebra ℂ C(X, ℂ)) (hv : IsVar O) :
    Function.Surjective (EvalPointOfSubalgebra O) := by
  intro φ
  obtain ⟨x, hx⟩ := hv.pts φ
  exact ⟨x, AlgHom.ext fun a => (hx a).symm⟩

def ComplexPointsHomeomorph (O : Subalgebra ℂ C(X, ℂ)) (hv : IsVar O) : X ≃ₜ NonPolarizableAndCovers.Pts O :=
  (evalPointOfSubalgebra_emb O hv.emb).toHomeomorphOfSurjective (evalPointOfSubalgebra_surj O hv)

theorem complexPointsHomeomorph_apply (O : Subalgebra ℂ C(X, ℂ)) (hv : IsVar O) (x : X) :
    ComplexPointsHomeomorph O hv x = EvalPointOfSubalgebra O x := rfl

end
end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
