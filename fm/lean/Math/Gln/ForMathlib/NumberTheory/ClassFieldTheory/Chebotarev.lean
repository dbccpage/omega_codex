import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.ArtinReciprocity

noncomputable section
namespace ClassFieldTheory
open Filter NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem hasBoundedErrorDensity_isFrobeniusAbove [IsGalois K L] (σ : Gal(L/K)) : HasBoundedErrorDensity (fun v : NonzeroPrime K => Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ)
    ((Nat.card {τ : Gal(L/K) // IsConj σ τ} : ℝ) / Nat.card Gal(L/K)) := by
  let F : IntermediateField K L := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : NumberField F := NumberField.of_module_finite K F
  obtain ⟨τ, hτ, hall⟩ := exists_generator_fixedField_zpowers σ
  have : IsCyclic Gal(L/F) := ⟨τ, hall⟩
  have : IsMulCommutative Gal(L/F) := IsCyclic.isMulCommutative
  have : IsAbelianGalois F L := IsAbelianGalois.mk
  obtain ⟨m, hm, hr, hk⟩ := exists_rayIdeals_le_ker_artinMap (K := F) (L := L)
  have hram : UnramifiedOutside L m := fun v hv => not_not.1 (mt (hr v).2 hv)
  have := hasBoundedErrorDensity_of_cyclic (K := K) τ hall (hasBoundedErrorDensity_of_rayIdeals_le_ker m hm hram hk τ)
  rwa [hτ] at this

theorem chebotarev (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)) :
    BoundedNearOne (fun s => primeSum (fun v : NonzeroPrime K => if Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ then 1 else 0) s
      - ((Nat.card {τ : Gal(L/K) // IsConj σ τ} : ℝ) / Nat.card Gal(L/K) * logPole s : ℝ)) ∧
    NumberField.Set.HasDirichletDensity {v : NonzeroPrime K | Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ}
      ((Nat.card {τ : Gal(L/K) // IsConj σ τ} : ℝ) / Nat.card Gal(L/K)) := by
  have h := hasBoundedErrorDensity_isFrobeniusAbove σ
  refine ⟨?_, HasBoundedErrorDensity.hasDirichletDensity _ _ h⟩
  rw [HasBoundedErrorDensity, funext (primeIndicator_apply _)] at h
  convert h

example : ChebotarevStatement := chebotarev

theorem exists_isFrobeniusAbove_of_eventually [IsGalois K L] (σ : Gal(L/K)) {P : NonzeroPrime K → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ v : NonzeroPrime K, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ ∧ P v := by
  have : Nonempty {τ : Gal(L/K) // IsConj σ τ} := ⟨⟨σ, IsConj.refl σ⟩⟩
  have hd := HasBoundedErrorDensity.infinite _ _ (div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)) (hasBoundedErrorDensity_isFrobeniusAbove σ)
  obtain ⟨v, hv, hP⟩ := ((frequently_cofinite_iff_infinite.2 hd).and_eventually h).exists
  exact ⟨v, hv.1, hv.2, hP⟩

end ClassFieldTheory
