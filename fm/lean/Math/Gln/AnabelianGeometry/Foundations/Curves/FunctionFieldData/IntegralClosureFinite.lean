import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData IntermediateField IntermediateField.algebraAdjoinAdjoin

theorem transcendental_red_coordinate₂ (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) : Transcendental X.k (X.red X.Dt.y) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfd, -, ⟨-, ⟨x, hx, -⟩, -⟩, -⟩ := hX
  intro halg
  have : FiniteDimensional X.k X.K0 :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : FiniteDimensional X.k X.K := Module.Finite.trans X.K0 X.K
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem red_eval_eq_aeval_map_residue (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) :
    X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y) =
      Polynomial.aeval (X.red X.Dt.y) (X.D0.map (IsLocalRing.residue X.Wk)) := by
  have hred := hX.2.2.2.2.2.2.2.2.2.2.2.1
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext c
  exact hred c

theorem reduction_eval_mem_adjoin_and_ne_zero (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) :
    X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y) ∈ FunctionFieldCuspElement.ReducedCoordinateRing X ∧
      X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y) ≠ 0 := by
  rw [red_eval_eq_aeval_map_residue X hX]
  refine ⟨Polynomial.aeval_mem_adjoin_singleton _ _, ?_⟩
  intro h0
  have hmon : (X.D0.map (IsLocalRing.residue X.Wk)).Monic :=
    hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.map _
  exact transcendental_red_coordinate₂ X hX ⟨_, hmon.ne_zero, h0⟩

theorem yD_ne_zero₂ (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) : X.yD ≠ 0 := by
  unfold FrobeniusLevelData.yD
  refine mul_ne_zero ?_ (reduction_eval_mem_adjoin_and_ne_zero X hX).2
  intro h0
  exact transcendental_red_coordinate₂ X hX (by rw [h0]; exact isAlgebraic_zero)

theorem exists_finite_adjoin_integral_elements (X : FrobeniusLevelData) (hX : X.IsFrobeniusLevelData) : ∃ G : Finset X.K,
    (∀ g ∈ G, IsIntegral (FunctionFieldCuspElement.ReducedCoordinateRing X) g) ∧
    ∀ o : X.K, IsIntegral (FunctionFieldCuspElement.ReducedCoordinateRing X) o → o ∈ Algebra.adjoin (FunctionFieldCuspElement.ReducedCoordinateRing X) (G : Set X.K) := by
  classical
  have ht := transcendental_red_coordinate₂ X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hfd, hgal, -⟩ := hX
  let A := FunctionFieldCuspElement.ReducedCoordinateRing X
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental X.k (X.red X.Dt.y) ht).toRingHom (AlgEquiv.surjective _)
  have : IsDedekindDomain A := inferInstance
  have : Algebra.IsSeparable X.K0 X.K := IsGalois.to_isSeparable
  have : Module.Finite A (integralClosure A X.K) :=
    IsIntegralClosure.finite A X.K0 X.K (integralClosure A X.K)
  obtain ⟨G', hG'⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A X.K)
  refine ⟨G'.image (fun g : integralClosure A X.K => (g : X.K)), ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.1 hg
    exact g'.2
  · intro o ho
    have h1 : (⟨o, ho⟩ : integralClosure A X.K) ∈ Submodule.span A (G' : Set _) := by
      rw [hG']; trivial
    have h2 := Submodule.mem_map_of_mem (f := (integralClosure A X.K).val.toLinearMap) h1
    rw [← Submodule.span_image] at h2
    have hset : ((G'.image (fun g : integralClosure A X.K => (g : X.K)) : Finset X.K) : Set X.K) =
        (integralClosure A X.K).val.toLinearMap '' (G' : Set _) := by
      rw [Finset.coe_image]; rfl
    rw [← hset] at h2
    exact Algebra.span_le_adjoin A _ h2

end Hzk
end G
end PadicSections
