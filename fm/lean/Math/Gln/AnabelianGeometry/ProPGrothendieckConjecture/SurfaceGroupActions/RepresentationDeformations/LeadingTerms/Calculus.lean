import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
section
variable {K I : Type} [CommRing K] (δ : I → FreeAlgebra K I)
def dualNumberDeformation : FreeAlgebra K I →ₐ[K] DualNumber (FreeAlgebra K I) := FreeAlgebra.lift K fun k => .inl (FreeAlgebra.ι K k) + .inr (δ k)
def dw : FreeAlgebra K I →ₗ[K] FreeAlgebra K I := ⟨⟨fun t => (dualNumberDeformation δ t).snd, fun _ _ => by simp⟩, fun _ _ => by simp⟩
theorem fst_dualNumberDeformation (t) : (dualNumberDeformation δ t).fst = t := DFunLike.congr_fun (show (TrivSqZeroExt.fstHom K _ _).comp (dualNumberDeformation δ) = .id K _ from FreeAlgebra.hom_ext (funext fun k => by simp [dualNumberDeformation])) t
theorem dw_generator (k) : dw δ (FreeAlgebra.ι K k) = δ k := show (dualNumberDeformation δ _).snd = _ by simp [dualNumberDeformation]
theorem freeAlgebraDerivation_one : dw δ 1 = 0 := show (dualNumberDeformation δ _).snd = _ by simp
theorem freeAlgebraDerivation_mul (x y) : dw δ (x * y) = dw δ x * y + x * dw δ y := show (dualNumberDeformation δ _).snd = _ by
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_dualNumberDeformation, fst_dualNumberDeformation, add_comm]; rfl
end
def LeadingTermCalculusRules : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ m (δ δ' : X.I → GeneratorFreeAlgebra X) (c : ℚ_[p]), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m δ' → IsHomogeneousLeadingTerm m (δ + c • δ')) ∧
  (∀ m m' (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → IsHomogeneousLeadingTerm m' δ' → IsHomogeneousLeadingTerm (m + m') fun i => dw δ (δ' i) - dw δ' (δ i)) ∧
  (∀ m (δ : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ → mu δ (FreeAlgebra.ι ℚ_[p]) + mu (FreeAlgebra.ι ℚ_[p]) δ ∈ SurfaceRelationIdeal X) ∧
  ∃ η > 0, ∀ S ∈ symplecticGroup (Fin X.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m (δ δ' : X.I → GeneratorFreeAlgebra X), IsHomogeneousLeadingTerm m δ →
    (∀ i, ∑ k, S i k • δ' k = FreeAlgebra.lift ℚ_[p] (fun j => (∑ k, S j k • FreeAlgebra.ι ℚ_[p] k : GeneratorFreeAlgebra X)) (δ i)) → IsHomogeneousLeadingTerm m δ'
end ProPGrothendieck.SurfaceGroupOuterActions.A
