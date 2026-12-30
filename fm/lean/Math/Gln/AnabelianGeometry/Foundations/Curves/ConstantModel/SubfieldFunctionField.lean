import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.SubfieldProperties

noncomputable section

open Classical Polynomial

namespace PadicSections.G.AlgebraicDescentFunctionField

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.GeneratedSubfieldModel

theorem alg_desc {R A B : Type} [CommRing R] [Field A] [Field B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Function.Injective f) (S : Set A) (y : A)
    (h : IsAlgebraic (Algebra.adjoin R (f '' S)) (f y)) : IsAlgebraic (Algebra.adjoin R S) y := by
  have hmap : (Algebra.adjoin R S).map f = Algebra.adjoin R (f '' S) := AlgHom.map_adjoin f S
  let e₁ := Subalgebra.equivMapOfInjective (Algebra.adjoin R S) f hf
  let e : Algebra.adjoin R S ≃ₐ[R] Algebra.adjoin R (f '' S) :=
    e₁.trans (Subalgebra.equivOfEq _ _ hmap)
  have he : ∀ c : Algebra.adjoin R S, ((e c : Algebra.adjoin R (f '' S)) : B) = f c := fun c => rfl
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨P.map (e.symm : Algebra.adjoin R (f '' S) →+* Algebra.adjoin R S), ?_, ?_⟩
  · exact fun h0 => hP0 (Polynomial.map_injective _ e.symm.injective (by rw [h0, Polynomial.map_zero]))
  · apply hf
    rw [map_zero, ← hP]
    simp only [aeval_def]
    rw [show f (eval₂ (algebraMap (Algebra.adjoin R S) A) y
        (P.map (e.symm : Algebra.adjoin R (f '' S) →+* Algebra.adjoin R S))) =
      (f : A →+* B) (eval₂ (algebraMap (Algebra.adjoin R S) A) y
        (P.map (e.symm : Algebra.adjoin R (f '' S) →+* Algebra.adjoin R S))) from rfl,
      Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    ext c
    have h1 := he (e.symm c)
    rw [AlgEquiv.apply_symm_apply] at h1
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    exact h1.symm

theorem ffP : SubfieldModelExistence := by
  intro p k Ω _ _ _ hp hU C hC J hJg hJd K₁ _ _ _ _ _ hbot
  obtain ⟨x₀, hx₀J, hx₀'⟩ := PadicSections.G.AlgebraicOfDependence.x0_exists C hC J hJg
  have hJa := PadicSections.G.AlgebraicOfDependence.isAlgebraic_adjoin_singleton_of_nonconstant C hC hbot J hJd x₀ hx₀J hx₀'
  set Φ := Phi K₁ C J with hΦ
  set S : Set Φ := ((↑) : Φ → C.F) ⁻¹' (J : Set C.F) with hS
  have htopS : IntermediateField.adjoin K₁ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have himg : Φ.val '' S = (J : Set C.F) := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro hw
        exact ⟨⟨w, IntermediateField.subset_adjoin K₁ _ hw⟩, hw, rfl⟩
    have hz : (z : C.F) ∈ (IntermediateField.adjoin K₁ S).map Φ.val := by
      rw [IntermediateField.adjoin_map, himg]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    have : w = z := Subtype.val_injective hwz
    rwa [← this]
  have hSfin : S.Finite := J.finite_toSet.preimage Subtype.val_injective.injOn
  let x : Φ := ⟨x₀, IntermediateField.subset_adjoin K₁ _ hx₀J⟩
  refine ⟨?_, ⟨x, ?_, ?_⟩, ?_⟩
  · rw [← htopS]
    exact IntermediateField.fg_def.2 ⟨S, hSfin, rfl⟩
  · intro halg
    have h1 : IsAlgebraic K₁ x₀ := halg.algHom Φ.val
    exact hx₀' (hC.1.2.2 x₀ (h1.tower_top Ω))
  · set M := IntermediateField.adjoin K₁ ({x} : Set Φ)
    have hSa : ∀ y ∈ S, IsIntegral M y := by
      intro y hy
      have h1 : IsAlgebraic (Algebra.adjoin K₁ ({x} : Set Φ)) y := by
        refine alg_desc Φ.val Subtype.val_injective {x} y ?_
        have : (Φ.val '' ({x} : Set Φ)) = ({x₀} : Set C.F) := by simp [x]
        rw [this]
        exact hJa _ hy
      have h2 : Algebra.adjoin K₁ ({x} : Set Φ) ≤ M.toSubalgebra :=
        Algebra.adjoin_le (IntermediateField.subset_adjoin K₁ _)
      exact (IsAlgebraic.tower_top_of_subalgebra_le h2 h1).isIntegral
    have hA := IntermediateField.isAlgebraic_adjoin (K := M) hSa
    refine ⟨fun z => ?_⟩
    have hz : z ∈ IntermediateField.adjoin M S := by
      have hle : IntermediateField.adjoin K₁ S ≤ (IntermediateField.adjoin M S).restrictScalars K₁ :=
        IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin M S)
      exact hle (htopS ▸ IntermediateField.mem_top)
    have := (hA.isAlgebraic (⟨z, hz⟩ : IntermediateField.adjoin M S)).algHom
      (IntermediateField.adjoin M S).val
    exact this
  · intro a ha
    have hint : IsIntegral K₁ a := ha.isIntegral
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K₁ (minpoly.irreducible hint)
    exact minpoly.mem_range_of_degree_eq_one K₁ a hdeg

end PadicSections.G.AlgebraicDescentFunctionField
