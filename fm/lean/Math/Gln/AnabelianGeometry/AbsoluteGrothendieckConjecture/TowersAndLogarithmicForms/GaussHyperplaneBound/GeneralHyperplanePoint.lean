import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneBound.GeneralHyperplane

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 MvPolynomial

noncomputable section
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

abbrev plF : Type := FractionRing (MvPolynomial (Fin n) ℂ_[p])
abbrev plC : Type := AlgebraicClosure (plF p n)
def generalHyperplaneVariable : Fin n → plC p n := fun j => algebraMap (plF p n) (plC p n) (algebraMap _ (plF p n) (X j : MvPolynomial (Fin n) ℂ_[p]))

variable {p n} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω]

theorem nonempty_algHom_of_isAlgClosed (F E K : Type) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] [IsAlgClosed K]
    [Algebra.IsAlgebraic F E] : Nonempty (E →ₐ[F] K) := ⟨IsAlgClosed.lift⟩

theorem exists_general_hyperplane_point_of_sum_eq_zero (θ x : Fin n → Ω) (k : Fin n) (hk : x k = 1) (hθ : AlgebraicIndependent ℂ_[p] θ)
    (hx : Algebra.trdeg ℂ_[p] (L0.Rat p x) = 1) (h0 : ∑ j, θ j * x j = 0) :
    ∃ z : Fin n → plC p n, sameClosureAndDimension p x z ∧ z k = 1 ∧ ∑ j, generalHyperplaneVariable p n j * z j = 0 := by
  have hinj : Function.Injective (aeval θ : MvPolynomial (Fin n) ℂ_[p] →ₐ[ℂ_[p]] Ω).toRingHom := hθ
  let _ : Algebra (plF p n) Ω := (IsFractionRing.lift (K := plF p n) hinj).toAlgebra
  have hal : ∀ a : MvPolynomial (Fin n) ℂ_[p], algebraMap (plF p n) Ω (algebraMap _ (plF p n) a) = aeval θ a :=
    fun a => IsFractionRing.lift_algebraMap hinj a
  have : IsScalarTower ℂ_[p] (plF p n) Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ_[p] (MvPolynomial (Fin n) ℂ_[p]) (plF p n), hal, AlgHom.commutes]
  have halg : ∀ j, IsAlgebraic (plF p n) (x j) := fun j =>
    (isAlgebraic_coord_of_mem_general_hyperplane θ x k hk hθ hx h0 j).ringHom_of_comp_eq
      ((algebraMap (MvPolynomial (Fin n) ℂ_[p]) (plF p n)).comp hθ.aevalEquiv.symm.toRingEquiv.toRingHom)
      (RingHom.id Ω) ((IsFractionRing.injective _ _).comp hθ.aevalEquiv.symm.injective) (by
        ext a
        obtain ⟨q, rfl⟩ := hθ.aevalEquiv.surjective a
        simp [hal])
  set E := IntermediateField.adjoin (plF p n) (Set.range x) with hE
  have : Algebra.IsAlgebraic (plF p n) E :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral)
  obtain ⟨φ⟩ := nonempty_algHom_of_isAlgClosed (plF p n) E (plC p n)
  let xE : Fin n → E := fun j => ⟨x j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
  refine ⟨fun j => φ (xE j), ?_, ?_, ?_⟩
  · exact sameClosureAndDimension_trans (sameClosureAndDimension_symm (sameClosureAndDimension_algHom (E.val.restrictScalars ℂ_[p]) xE))
      (sameClosureAndDimension_algHom (φ.restrictScalars ℂ_[p]) xE)
  · have : xE k = 1 := Subtype.ext hk
    simp [this]
  · have h1 : ∑ j, algebraMap (plF p n) E (algebraMap _ (plF p n) (X j : MvPolynomial (Fin n) ℂ_[p])) * xE j = 0 := by
      apply E.val.toRingHom.injective
      rw [map_zero, map_sum, ← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      exact (hal _).trans (aeval_X _ _)
    have h2 := congrArg φ h1
    simpa [generalHyperplaneVariable] using h2

theorem exists_general_hyperplane_point_of_trdeg_eq_one (y : Fin n → Ω) (hy : Algebra.trdeg ℂ_[p] (L0.Rat p y) = 1) :
    ∃ (k : Fin n) (z : Fin n → plC p n), sameClosureAndDimension p y z ∧ z k = 1 ∧ ∑ j, generalHyperplaneVariable p n j * z j = 0 := by
  obtain ⟨j0, k, ht⟩ := exists_transcendental_div_of_trdeg_eq_one y hy
  have hk : y k ≠ 0 := fun h => ht (by rw [h, div_zero]; exact isAlgebraic_zero)
  have hjk : j0 ≠ k := fun h => ht (by rw [h, div_self hk]; exact isAlgebraic_one)
  set x := (y k)⁻¹ • y with hx
  have hxk : x k = 1 := inv_mul_cancel₀ hk
  have hxt : Transcendental ℂ_[p] (x j0) := by
    rw [div_eq_inv_mul] at ht; exact ht
  let R := MvPolynomial (Fin n) Ω
  let ψ : R →ₐ[ℂ_[p]] FractionRing R := IsScalarTower.toAlgHom ℂ_[p] R (FractionRing R)
  let χ : Ω →ₐ[ℂ_[p]] FractionRing R := ψ.comp (IsScalarTower.toAlgHom ℂ_[p] Ω R)
  have e1 : sameClosureAndDimension p y fun i => χ (x i) := sameClosureAndDimension_trans (sameClosureAndDimension_smul (inv_ne_zero hk) y) (sameClosureAndDimension_algHom χ x)
  obtain ⟨z, h1, h2, h3⟩ := exists_general_hyperplane_point_of_sum_eq_zero (ψ ∘ generalHyperplaneThrough x k) (fun i => χ (x i)) k (by simp [hxk])
    ((algebraicIndependent_generalHyperplaneThrough x k j0 hjk hxt).map' (IsFractionRing.injective R _)) (e1.2.2 ▸ hy) (by
      have h : ∑ j, generalHyperplaneThrough x k j * C (x j) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hxk, map_one, mul_one, add_eq_zero_iff_eq_neg, generalHyperplaneThrough,
          Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h' := congrArg ψ h
      rw [map_sum, map_zero] at h'
      rw [← h']
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; rfl)
  exact ⟨k, z, sameClosureAndDimension_trans e1 h1, h2, h3⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
