import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ArtinCohomology
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Composition
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Resolution
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.ZetaProduct
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Transfer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open CompletedGroupRing

theorem Artin.exists_computes {K k S : Type} [Field K] {X : Extension K} (p : Presentation X) {ℓ : ℕ}
    [Fact ℓ.Prime] [NormedField k] [IsUltrametricDist k] [CompleteSpace k] [Module ℤ_[ℓ] k]
    [ContinuousSMul ℤ_[ℓ] k] [Fintype S] [DecidableEq S] (r : CompletedGroupRing ℓ X.E →+* Matrix S S k)
    (hr : Continuous r) :
    ∃ C : Comparison (fun g : X.Δ => of ℓ g.1) (p.row ℓ) (p.column ℓ), C.Computes r := by
  have : CompactSpace X.Δ :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage X.continuous).isCompact
  have h := LyndonResolution.isExact_augmentation ℓ p.isPresentation (by have := p.hyperbolic; omega)
  obtain ⟨C⟩ := nonempty_comparison h (of ℓ) continuous_of augmentation_of
  obtain ⟨j, hj, j_of⟩ : ∃ j : CompletedGroupRing ℓ X.Δ →+* CompletedGroupRing ℓ X.E,
      Continuous j ∧ ∀ g, j (of ℓ g) = of ℓ g.1 :=
    ⟨map ℓ X.Δ.subtype continuous_subtype_val, continuous_map _ _, map_of _ _⟩
  have hC := C.computes (r := r.comp j) h (fun _ => rfl) (hr.comp hj)
  have group : (fun g : X.Δ => of ℓ g.1) = j ∘ of ℓ := (funext j_of).symm
  have row : p.row ℓ = j ∘ fun i => of ℓ (Sum.elim (Sum.elim p.a p.b) p.c i) - 1 :=
    funext fun i => by simp [Presentation.row, j_of]
  have column : p.column ℓ = j ∘ foxDerivative (of ℓ) p.a p.b p.c := funext <| by
    rintro ((i | i) | i) <;> simp [Presentation.column, foxDerivative, j_of]
  rw [group, row, column]
  exact ⟨C.map j hj, hC.injective, hC.exists_one, hC.exists_two⟩

theorem lObjectArtinValues : LObjectArtinValues := by
  intro K _ _ X hX ℓ _ _ e x hx k _ _ _ _ _ N d η
  have := IsUltrametricDist.of_normedAlgebra ℚ_[ℓ] (L := k)
  have := FiniteDimensional.complete ℚ_[ℓ] k
  have : ContinuousSMul ℤ_[ℓ] ℚ_[ℓ] := continuousSMul_of_algebraMap _ _ continuous_subtype_val
  have : ContinuousSMul ℤ_[ℓ] k := IsScalarTower.continuousSMul ℚ_[ℓ]
  obtain ⟨p⟩ : Nonempty (Presentation X) :=
    have ⟨g, n, h, a, b, c, hp, hc⟩ := hX.type
    ⟨g, n, a, b, c, h, hp, hc⟩
  have h := foxResolution K X p ℓ
  have F (v) : p.Lift ℓ (e v) := (Join.nonempty_lift h _).some
  obtain ⟨y, hy, value⟩ := transferOfProduct _ _ _ (Place K) _ _ _ h _ F
  simp only [map_of] at hy
  obtain rfl := transferUnique _ _ _ _ _ _ hy hx
  let r := ((MonoidAlgebra.lift ℤ_[ℓ] _ _ η).comp (component ℓ N)).toRingHom
  have hr : Continuous r := continuous_comp_component N (MonoidAlgebra.lift ℤ_[ℓ] _ _ η).toLinearMap
  have hη : η.comp (QuotientGroup.mk' _) = r.toMonoidHom.comp (of ℓ) :=
    MonoidHom.ext fun g => by simp [r]
  obtain ⟨C, hC⟩ := Artin.exists_computes p r hr
  choose Q hQ hv using fun v => hC.value_eq h hr (F v) continuous_of
  exact ⟨Q, hη ▸ hQ, funext hv ▸ value _ _ r⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
