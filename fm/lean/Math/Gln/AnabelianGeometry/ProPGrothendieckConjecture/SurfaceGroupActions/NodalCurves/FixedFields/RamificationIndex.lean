import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem isGalois_fixedField_and_exists_mulEquiv {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] [FiniteDimensional K M] (D : Subgroup (M ≃ₐ[K] M))
    (h : ∀ f, (∃ a, algebraMap L M a = f) ↔ ∀ γ ∈ D, γ f = f) :
    IsGalois L M ∧ ∃ φ : D ≃* (M ≃ₐ[L] M), ∀ γ f, φ γ f = γ.1 f := by
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  let ψ : D →* (M ≃ₐ[L] M) :=
    { toFun := fun γ => AlgEquiv.ofRingEquiv (f := γ.1.toRingEquiv) fun a => (h _).1 ⟨a, rfl⟩ γ.1 γ.2
      map_one' := AlgEquiv.ext fun _ => rfl
      map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }
  refine ⟨IsGalois.of_fixedField_eq_bot L M (eq_bot_iff.2 fun f hf => ?_), MulEquiv.ofBijective ψ ⟨fun a b hab => ?_, fun σ => ?_⟩, fun _ _ => rfl⟩
  · rw [IntermediateField.mem_fixedField_iff] at hf
    exact IntermediateField.mem_bot.2 ((h f).2 fun γ hγ => hf (ψ ⟨γ, hγ⟩) trivial)
  · exact Subtype.ext (AlgEquiv.ext fun f => DFunLike.congr_fun hab f)
  · have : σ.restrictScalars K ∈ D := by
      rw [← IntermediateField.fixingSubgroup_fixedField D, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      obtain ⟨a, rfl⟩ := (h x).2 hx
      exact σ.commutes a
    exact ⟨⟨_, this⟩, AlgEquiv.ext fun _ => rfl⟩

variable {k : Type} [Field k]

theorem quotientGenus_tower {M L : CoordinatisedFunctionField k} (i : L.F →ₐ[RatFunc k] M.F) : letI := i.toRingHom.toAlgebra
    IsScalarTower (RatFunc k) L.F M.F ∧ IsScalarTower k L.F M.F ∧ FiniteDimensional L.F M.F := by
  letI := i.toRingHom.toAlgebra
  have h : IsScalarTower (RatFunc k) L.F M.F := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  refine ⟨h, IsScalarTower.of_algebraMap_eq fun a => ?_, Module.Finite.of_restrictScalars_finite (RatFunc k) _ _⟩
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) L.F, IsScalarTower.algebraMap_apply k (RatFunc k) M.F]
  exact (i.commutes _).symm

theorem isGalois_of_range_eq_fixedField {M L : CoordinatisedFunctionField k} {D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)} (i : L.F →ₐ[RatFunc k] M.F)
    (h : ∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) : letI := i.toRingHom.toAlgebra
    IsGalois L.F M.F ∧ ∃ φ : D ≃* (M.F ≃ₐ[L.F] M.F), ∀ γ f, φ γ f = γ.1 f := by
  letI := i.toRingHom.toAlgebra
  have := (quotientGenus_tower i).1
  exact isGalois_fixedField_and_exists_mulEquiv D h

variable [CharZero k] [IsAlgClosed k]

theorem ord_map_eq_card_stabilizer_mul {M L : CoordinatisedFunctionField k} {D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)} (i : L.F →ₐ[RatFunc k] M.F)
    (h : ∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) {P : M.FunctionFieldPlace} {R : L.FunctionFieldPlace} (hq : ∀ f, f ∈ R.1 ↔ i f ∈ P.1) (f : L.F) :
    ord P (i f) = (Nat.card {γ : D // ∀ g, γ.1 g ∈ P.1 ↔ g ∈ P.1} : ℤ) * ord R f := by
  letI := i.toRingHom.toAlgebra
  obtain ⟨_, _, _⟩ := quotientGenus_tower i
  obtain ⟨_, φ, hφ⟩ := isGalois_of_range_eq_fixedField i h
  have hc : P.1.comap (algebraMap L.F M.F) = R.1 := ValuationSubring.ext _ _ fun g => (hq g).symm
  obtain ⟨t, ht⟩ := exists_isUnif_thm R
  have h1 := (card_placeDecompositionGroup hc ht).1
  have h2 := ((fund (k := k) (F := L.F) M.F).2 R t ht).2.1 P hc
  have h3 : Nat.card {γ : D // ∀ g, γ.1 g ∈ P.1 ↔ g ∈ P.1} = Nat.card (placeDecompositionGroup₂ (F := L.F) P) :=
    Nat.card_congr (φ.toEquiv.subtypeEquiv fun γ => forall_congr' fun g => by
      change _ ↔ (g ∈ P.1 ↔ φ γ g ∈ P.1)
      rw [hφ]; exact iff_comm)
  rw [h3, h1, Int.toNat_of_nonneg (by omega)]
  exact ord_algebraMap_eq_ramification_mul hc ht f
end ProPGrothendieck.NodalCurveReduction
