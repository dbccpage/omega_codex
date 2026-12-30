import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.Statement
open NumberField IsDedekindDomain Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.AlgebraicClosureModel
open CharactersWithLocalConditions (Fld Qb Zb)
variable {F : Type} [Field F] [NumberField F]
abbrev A (F : Type) [Field F] := AlgebraicClosure F

theorem ex_model (F : Type) [Field F] [NumberField F] : ∃ (f : Fld) (θ : A F ≃+* Qb) (σ : F ≃+* f),
    ∀ x, ((σ x : f) : Qb) = θ (algebraMap F (A F) x) := by
  have : Algebra.IsAlgebraic ℚ (A F) := Algebra.IsAlgebraic.trans ℚ F (A F)
  have : IsAlgClosure ℚ (A F) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
  let θ : A F ≃+* Qb := (IsAlgClosure.equiv ℚ (A F) Qb).toRingEquiv
  let j : F →ₐ[ℚ] Qb := (θ.toRingHom.comp (algebraMap F (A F))).toRatAlgHom
  exact ⟨j.fieldRange, θ, (AlgEquiv.ofInjectiveField j).toRingEquiv, fun x => rfl⟩

variable {f : Fld} (θ : A F ≃+* Qb) (σ : F ≃+* f) (h : ∀ x, ((σ x : f) : Qb) = θ (algebraMap F (A F) x))

def Φ : CharactersWithLocalConditions.Gal f →* (A F ≃ₐ[F] A F) where
  toFun g := AlgEquiv.ofRingEquiv (f := θ.trans (g.1.toRingEquiv.trans θ.symm)) fun x => by
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (σ x).2
    rw [h] at this
    simp [this]
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp

theorem Φ_app (g : CharactersWithLocalConditions.Gal f) (x : A F) : θ (Φ θ σ h g x) = g.1 (θ x) := by
  simp [Φ]

theorem Φ_surj : Function.Surjective (Φ θ σ h) := fun s => by
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := θ.symm.trans (s.toRingEquiv.trans θ)) fun x => by simp, ?_⟩, ?_⟩
  · refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    obtain ⟨y, hy⟩ := σ.surjective ⟨x, hx⟩
    have := h y
    rw [hy] at this
    change x = _ at this
    simp [this]
  · ext x; simp [Φ]

theorem Φ_cont : Continuous (Φ θ σ h) := by
  refine continuous_of_continuousAt_one _ ?_
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  have : Module.Finite ℚ E := Module.Finite.trans F E
  let j : E →ₐ[ℚ] Qb := (θ.toRingHom.comp (algebraMap E (A F))).toRatAlgHom
  have hf : FiniteDimensional ℚ j.fieldRange := (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional
  have : (j.fieldRange.fixingSubgroup : Set CharactersWithLocalConditions.G) ∈ 𝓝 (1 : CharactersWithLocalConditions.G) :=
    (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨_, hf, le_rfl⟩
  have h2 : Subtype.val ⁻¹' (j.fieldRange.fixingSubgroup : Set CharactersWithLocalConditions.G) ∈ 𝓝 (1 : CharactersWithLocalConditions.Gal f) :=
    (continuous_subtype_val.continuousAt (x := (1 : CharactersWithLocalConditions.Gal f))).preimage_mem_nhds this
  rw [mem_map]
  refine mem_of_superset h2 fun g hg => hEU ?_
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => θ.injective ?_
  rw [Φ_app]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ ⟨⟨x, hx⟩, rfl⟩

abbrev T : 𝓞 (A F) ≃+* Zb := RingOfIntegers.mapRingEquiv θ

theorem T_smul (g : CharactersWithLocalConditions.Gal f) (x : 𝓞 (A F)) : T θ (Φ θ σ h g • x) = g.1 • T θ x :=
  Subtype.ext (Φ_app θ σ h g x)

include h in
theorem T_alg (x : 𝓞 F) : T θ (algebraMap (𝓞 F) _ x) =
    algebraMap (𝓞 f) Zb (RingOfIntegers.mapRingHom (σ : F →+* f) x) :=
  Subtype.ext (h x).symm
end RamanujanSelberg.AlgebraicClosureModel
