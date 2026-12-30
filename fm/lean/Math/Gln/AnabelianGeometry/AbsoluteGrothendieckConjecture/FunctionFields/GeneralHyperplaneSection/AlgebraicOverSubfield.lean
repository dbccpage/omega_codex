import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PointsAndPlaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section

theorem isAlgebraic_map_of_compatible {R S A B : Type*} [Field R] [Field S] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra S B] (ψ : R →+* S) (f : A →+* B)
    (hcomp : ∀ r, f (algebraMap R A r) = algebraMap S B (ψ r)) {b : A} (hb : IsAlgebraic R b) :
    IsAlgebraic S (f b) := by
  obtain ⟨p, hp, hpb⟩ := hb
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
  have h1 : (algebraMap S B).comp ψ = f.comp (algebraMap R A) := by
    ext r; exact (hcomp r).symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, h1, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    hpb, map_zero]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem algebraMap_ratFunc_mem_adjoin_X (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ k⟮algebraMap (RatFunc k) F RatFunc.X⟯ := by
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hp : ∀ p : Polynomial k, algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) p) ∈ k⟮x⟯ := by
    intro p
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← Polynomial.aeval_algebraMap_apply]
    exact IntermediateField.algebra_adjoin_le_adjoin k {x} (Polynomial.aeval_mem_adjoin_singleton k x)
  rw [← RatFunc.num_div_denom g, map_div₀]
  exact div_mem (hp _) (hp _)

theorem alg_x (b : F) : IsAlgebraic k⟮algebraMap (RatFunc k) F RatFunc.X⟯ b := by
  have hb : IsAlgebraic (RatFunc k) b := Algebra.IsAlgebraic.isAlgebraic b
  let ψ : RatFunc k →+* k⟮algebraMap (RatFunc k) F RatFunc.X⟯ :=
    (algebraMap (RatFunc k) F).codRestrict _ algebraMap_ratFunc_mem_adjoin_X
  simpa using isAlgebraic_map_of_compatible ψ (RingHom.id F) (fun r => rfl) hb

theorem trdeg_lt_aleph0₂ : Algebra.trdeg k F < Cardinal.aleph0 := by
  have h1 : Algebra.IsAlgebraic k⟮algebraMap (RatFunc k) F RatFunc.X⟯ F := ⟨alg_x⟩
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k {algebraMap (RatFunc k) F RatFunc.X}) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 h1
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (s := {algebraMap (RatFunc k) F RatFunc.X})
    (A := F)).trans_lt
    (by simp)

theorem img_alg {k' : Type} [Field k'] [Algebra k k'] (φ : F →ₐ[k] k') :
    ∀ y ∈ φ.fieldRange, IsAlgebraic k⟮φ (algebraMap (RatFunc k) F RatFunc.X)⟯ y := by
  intro y hy
  obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  set x := algebraMap (RatFunc k) F RatFunc.X
  have hmem : ∀ e : k⟮x⟯, φ e ∈ k⟮φ x⟯ := by
    intro e
    have : φ e ∈ (k⟮x⟯).map φ := ⟨e, e.2, rfl⟩
    rwa [IntermediateField.adjoin_map, Set.image_singleton] at this
  let ψ : k⟮x⟯ →+* k⟮φ x⟯ := (φ.toRingHom.comp (algebraMap k⟮x⟯ F)).codRestrict _ hmem
  exact isAlgebraic_map_of_compatible ψ φ.toRingHom (fun r => rfl) (alg_x b)

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
