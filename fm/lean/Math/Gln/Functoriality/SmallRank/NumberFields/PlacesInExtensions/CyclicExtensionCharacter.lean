import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eta_val_pow (C : CycExt k k' d s σ η) (x) : η.χ x ^ d = 1 := by
  obtain ⟨le, mem, res, ⟨ξ, hξ, hs⟩, χ, hχ, hη⟩ := C
  have hc : Continuous χ := AutomorphicRepresentationsGL.cont_fin (N := k') inferInstance fun g hg => (hχ g).2 hg
  refine AutomorphicRepresentationsGL.IsArt.pow hc hη d (fun g => ?_) x
  have e1 : ξ g ^ d = 1 := by
    obtain ⟨a, ha⟩ : ∃ a : ZMod d, ξ g = Multiplicative.ofAdd a := ⟨Multiplicative.toAdd (ξ g), rfl⟩
    rw [ha, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have e2 : ((g ^ d : Gal k) : G) ∈ Gal k' := (hξ (g ^ d)).1 (by rw [map_pow, e1])
  rw [← map_pow]; exact (hχ (g ^ d)).2 e2
theorem eta_pow (C : CycExt k k' d s σ η) : η.pow d = Hecke.one k :=
  AutomorphicRepresentationsGL.Hecke.ext' fun x => by
    show (((η.χ ^ (d : ℤ)) x : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ)
    simp [eta_val_pow C x]
theorem isUnitaryHeckeCharacter_of_cyclic_prime (C : CycExt k k' d s σ η) (hd : d.Prime) : UH η := fun a => by
  have e : ((η.χ a : ℂˣ) : ℂ) ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, eta_val_pow C a, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one e hd.ne_zero
theorem eta_unr_ae (η : Hecke k) : ∀ᶠ v in cofinite, η.Unr v := (LocalCoefficients.BaseChangeRankOne.unr_ae η).mono fun _ h => h
theorem splitIn_complexConj_iff (P : AutomorphicTensorProduct.Places) (SF : AutomorphicTensorProduct.SplitF) (C : CycExt k k' d s σ η) (hd : d.Prime) [IsCMField k] [IsCMField k']
    (v : AutomorphicTensorProduct.Pl k) : SplitIn C.le (cv v) ↔ SplitIn C.le v := by
  have inv : ∀ w : AutomorphicTensorProduct.Pl k', cv (cv w) = w := fun w => ((SF k' k' k' le_rfl le_rfl).2.2.2.2.1 w).1
  have inv0 : ∀ u : AutomorphicTensorProduct.Pl k, cv (cv u) = u := fun u => ((SF k k k le_rfl le_rfl).2.2.2.2.1 u).1
  have com : ∀ w, und C.le (cv w) = cv (und C.le w) := fun w => (P k k' d s σ η C hd v).2.2.2.2.2.2 w
  have e : {w | und C.le w = cv v} = cv '' {w | und C.le w = v} := by
    ext w; constructor
    · intro hw; exact ⟨cv w, by simp only [Set.mem_ofPred_eq] at hw ⊢; rw [com, hw, inv0], inv w⟩
    · rintro ⟨w', hw', rfl⟩; simp only [Set.mem_ofPred_eq] at hw' ⊢; rw [com, hw']
  unfold SplitIn
  rw [e, Set.ncard_image_of_injective _ (Function.LeftInverse.injective inv)]
end BaseChangeAndInduction
