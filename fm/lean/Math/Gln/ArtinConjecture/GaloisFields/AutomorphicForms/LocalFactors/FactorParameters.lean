import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.HighestWeightLocal
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.TrivialCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.WeightZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.CochainParameters
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open ContinuousLinearMap (adjoint)
open NumberField
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
open ArtinGalois.ArchimedeanStandardDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.locxof
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
theorem kFiniteCoefficientSpan_eq_of_unitaryEquiv {N : ℕ} {Y Y' : SymplecticTransfer.URep (GL (Fin N) ℂ)} (e : Y.E ≃ₗᵢ[ℂ] Y'.E)
    (he : ∀ g x, e (Y.ρ g x) = Y'.ρ g (e x)) (u₀ : Y.E) : kFiniteCoefficientSpan Y' (e u₀) = kFiniteCoefficientSpan Y u₀ := by
  have hk : ∀ u, Y'.IsKFiniteVector (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) (e u) ↔ Y.IsKFiniteVector (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) u := by
    intro u
    have hs : Submodule.span ℂ ((fun k => Y'.ρ k (e u)) '' AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) =
        (Submodule.span ℂ ((fun k => Y.ρ k u) '' AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N))).map (e.toLinearEquiv : Y.E →ₗ[ℂ] Y'.E) := by
      rw [Submodule.map_span, Set.image_image]
      simp [he]
    unfold SymplecticTransfer.URep.IsKFiniteVector
    rw [hs]
    exact ⟨fun h => Module.Finite.equiv (e.toLinearEquiv.submoduleMap _).symm,
      fun h => Module.Finite.equiv (e.toLinearEquiv.submoduleMap _)⟩
  have hc : ∀ u, Y'.co (e u) (e u₀) = Y.co u u₀ := fun u => funext fun g => by
    simp only [SymplecticTransfer.URep.co, ← he, LinearIsometryEquiv.inner_map_map]
  unfold kFiniteCoefficientSpan
  congr 1
  ext f
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨u, rfl⟩ := e.surjective v
    exact ⟨u, (hk u).1 hv, hc u⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e u, (hk u).2 hu, (hc u).symm⟩
theorem uEq_of_occF {I : Type} [DecidableEq I] {N : ℕ} {X : SymplecticTransfer.URep (I → GL (Fin N) ℂ)} {i : I}
    {Y Y' : SymplecticTransfer.URep (GL (Fin N) ℂ)} (o : OccursAlongFactor₂ X i Y) (o' : OccursAlongFactor₂ X i Y') : UEq Y Y' := by
  obtain ⟨T, hT, T0⟩ := o
  obtain ⟨T', hT', T0'⟩ := o'
  refine UnitaryBaseChange.ExteriorWeightCohomology.ueq_of_homG_ne_bot (UnitaryTraceComparison.Arc.down ((Submodule.ne_bot_iff _).2 ⟨T', hT', T0'⟩) (fun h => ?_) (ι := MonoidHom.id _)
    (by rw [MonoidHom.comp_id]; exact (Submodule.ne_bot_iff _).2 ⟨T, hT, T0⟩))
  refine ⟨h i, Function.update h i 1, fun a => funext fun k => ?_, funext fun k => ?_⟩
  · by_cases e : k = i
    · subst e; simp [UnitaryBaseChange.singleTerm₂]
    · simp [UnitaryBaseChange.singleTerm₂, e]
  · by_cases e : k = i
    · subst e; simp [UnitaryBaseChange.singleTerm₂]
    · simp [UnitaryBaseChange.singleTerm₂, e]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (GiN E n)] [LG (AutomorphicCohomology.GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}
theorem params (u : GeneralLinearDatum₂ l) {Zs Pi} (cor : u.d.cor Zs Pi) {X} (o : IsArchComponent u.d.g X Zs) (i : (A0 E n).I) {Y} (oY : OccursAlongFactor₂ X i Y) :
    ∃ u₀ : Y.E, u₀ ≠ 0 ∧ ∃ φ, AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ := by
  obtain ⟨Y₀, oY₀, u₀, u0, φ, hφ⟩ := u.spectralCorrespondence₂.occ _ _ cor X o i
  obtain ⟨e, he⟩ := uEq_of_occF oY₀ oY
  exact ⟨e u₀, by simpa using u0, φ, by rw [kFiniteCoefficientSpan_eq_of_unitaryEquiv e he u₀]; exact hφ⟩
theorem line (u : GeneralLinearDatum₂ l) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) {X} (o : IsArchComponent u.d.g X Zs)
    (i : (A0 E n).I) {Y} (oY : OccursAlongFactor₂ X i Y) :
    (∀ j, (l.a (AutomorphicRepresentationsGL.coE i) j + l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j.rev : ℝ) = l.ex) ∧
    ∃ u₀ : Y.E, u₀ ≠ 0 ∧ AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) (Finset.univ.val.map fun j : Fin (n + 1) =>
      (l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j.rev - l.a (AutomorphicRepresentationsGL.coE i) j - (((n + 1 : ℕ) : ℤ) - 1 - 2 * j), (0 : ℂ))) ∧
      ∀ x ∈ (u.c i).RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → (n + 1) * (n + 1 - 1) / 2 ≤ p.1.card := by
  obtain ⟨u₀, u0, φ, hφ⟩ := params u cor o i oY
  obtain ⟨-, -, bd⟩ := u.spectralCorrespondence₂.inf _ _ cor X o i Y oY u₀ u0 φ hφ
  obtain ⟨v1, v2⟩ := ArtinGaloisProofs.HarmonicModuleWeight.vals u cor y0 hy o i oY u0 hφ
  obtain ⟨h1, h2⟩ := AutomorphicCohomology.purN_proof (n + 1) Y u₀ φ _ _ (l.ex / 2) u0 (l.anti _) (l.anti _) hφ bd v1 v2 (Nat.succ_pos n)
  refine ⟨fun j => by rw [h1 j]; ring, u₀, u0, h2 ▸ hφ, fun x hx p hp => ?_⟩
  exact ((ArtinGaloisProofs.HarmonicModuleWeight.place AutomorphicCohomology.purN_proof AutomorphicCohomology.temperedPrincipalSeriesCochains_holds u i u0 hφ bd v1 v2).2.2 x hx p hp).1
end ArtinGaloisProofs.locxof
set_option maxHeartbeats 800000 in
theorem ArtinGalois.CochainHighestWeightDetection.locXOf_holds : ArtinGalois.CochainHighestWeightDetection.LocXOf := by
  unfold ArtinGalois.CochainHighestWeightDetection.LocXOf ArtinGalois.CochainHighestWeightDetection.HarmonicCochainLocalIndex
  intro hw _ E _ _ n _ _ l u i
  by_cases hs : ∀ j, (l.a (AutomorphicRepresentationsGL.coE i) j + l.a (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) j.rev : ℝ) = l.ex
  · obtain ⟨p0, hp⟩ := hw (n + 1) (ArtinGalois.ArchimedeanStandardDatum.dN l i) (ArtinGalois.ArchimedeanStandardDatum.dN' l i) _ _ (l.ξ i) (l.ξ' i) l.ex (u.c i) (l.anti _) (l.anti _)
      (l.hw i) (l.hw' i) (u.cW i) hs
    refine ⟨p0, fun Zs Pi y X Y cor y0 hy o oY => ?_⟩
    obtain ⟨-, u₀, u0, hφ, hd⟩ := ArtinGaloisProofs.locxof.line u cor y0 hy o i oY
    exact ⟨hd, hp Y u₀ u0 hφ⟩
  · obtain ⟨-, -, v, v0, -⟩ := l.hw i
    obtain ⟨a, -⟩ := Function.ne_iff.1 v0
    obtain ⟨-, -, w, w0, -⟩ := l.hw' i
    obtain ⟨b, -⟩ := Function.ne_iff.1 w0
    refine ⟨(∅, (a, b)), fun Zs Pi y X Y cor y0 hy o oY => ?_⟩
    exact absurd (ArtinGaloisProofs.locxof.line u cor y0 hy o i oY).1 hs
