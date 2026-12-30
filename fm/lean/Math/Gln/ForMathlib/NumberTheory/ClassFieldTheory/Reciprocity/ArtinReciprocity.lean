import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Reciprocity.Cyclic
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Statements

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_isRayCharacter_of_galoisCharacter (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) :
    ∃ (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ), m ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m → ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      IsRayCharacter m χ ∧ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ σ : Gal(L/K), IsFrobeniusAbove v σ → ψ σ = χ v := by
  obtain ⟨F, _, _, φ, -, hφ⟩ := exists_isCyclic_character_descend ψ
  have : NumberField F := NumberField.of_module_finite K F
  obtain ⟨m, hm, hr, hker⟩ := exists_rayIdeals_le_ker_artinMap_of_ker_le (K := K) (L := F) (fun m hm hr => ker_artinMap_inf_le_normGroup m hm hr)
  refine ⟨m, φ ∘ frobeniusElement F, hm, fun v hv hu => (hr v).mp hv ((isUnramifiedIn_tower_iff (L := F) v).mp hu).1, ?_, ?_⟩
  · intro d hd
    rw [MonoidHom.mem_ker, ← comp_idealLift, MonoidHom.comp_apply, ← artinMap, MonoidHom.mem_ker.1 (hker hd), map_one]
  · intro v hv σ hσ
    have hu : Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal := not_not.1 (mt (hr v).2 hv)
    rw [← hφ σ, Function.comp_apply, ← (isFrobeniusAbove_iff_frobeniusElement_eq v hu _).1 (IsFrobeniusAbove.restrictNormal (L := F) v σ hσ)]

example : GaloisToHeckeStatement := exists_isRayCharacter_of_galoisCharacter

theorem exists_rayIdeals_le_ker_artinMap [IsAbelianGalois K L] :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧ rayIdeals m₀ ≤ (artinMap L).ker := by
  obtain ⟨r, hr0, hr⟩ := exists_ideal_dvd_iff_not_isUnramifiedIn (K := K) (L := L)
  have hex : ∀ σ : Gal(L/K), ∃ m : Ideal (𝓞 K), m ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m → ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      ∀ d ∈ rayIdeals m, d ∈ coprimeIdeals (r * m) → σ ≠ 1 → artinMap L d ≠ σ := by
    intro σ
    by_cases hσ : σ = 1
    · exact ⟨r, hr0, fun v => (hr v).mp, fun d _ _ h => absurd hσ h⟩
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(L/K) ℂ hσ
    obtain ⟨m, χ, hm, hmr, hray, hχ⟩ := exists_isRayCharacter_of_galoisCharacter K L ψ
    refine ⟨m, hm, hmr, fun d hd hI _ he => hψ ?_⟩
    have h1 : ψ.comp (artinMap L) d = idealLift χ d := map_eq_of_mem_coprimeIdeals _ _ _ (fun v hv => by
      rw [MonoidHom.comp_apply, artinMap_ofPrime, idealLift_ofPrime]
      exact hχ v (fun h => hv (dvd_mul_of_dvd_right h r)) _ (isFrobeniusAbove_frobeniusElement v)) d hI
    rw [← he, ← MonoidHom.comp_apply, h1]
    exact hray hd
  choose m hm hmr hmσ using hex
  refine ⟨r * ∏ σ, m σ, mul_ne_zero hr0 (Finset.prod_ne_zero_iff.mpr fun σ _ => hm σ),
    fun v => ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left ((hr v).mpr h) _⟩, ?_⟩
  · rcases v.prime.dvd_or_dvd h with h | h
    · exact (hr v).mp h
    · obtain ⟨σ, -, hσ⟩ := v.prime.exists_mem_finset_dvd h
      exact hmr σ v hσ
  · intro d hd
    by_contra hne
    have hdvd : r * m (artinMap L d) ∣ r * ∏ σ, m σ :=
      mul_dvd_mul_left r (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    exact hmσ (artinMap L d) d (rayIdeals_anti _ _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) r) hd)
      (coprimeIdeals_anti _ _ hdvd (rayIdeals_le_coprimeIdeals _ hd)) hne rfl

theorem artin_reciprocity_of_rayIdeals_le_ker [IsAbelianGalois K L] (m₀ : Ideal (𝓞 K)) (hr : ∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal)
    (hk : rayIdeals m₀ ≤ (artinMap L).ker) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (hd : m₀ ∣ m) :
    (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ σ : Gal(L/K), IsFrobeniusAbove v σ ↔ σ = artinMap L (ofPrime v)) ∧
      (coprimeIdeals m).map (artinMap L) = ⊤ ∧ (artinMap L).ker ⊓ coprimeIdeals m = normGroup L m := by
  have hram : UnramifiedOutside L m := fun v hv => not_not.1 fun h => hv (((hr v).2 h).trans hd)
  refine ⟨fun v hv σ => ?_, map_artinMap_coprimeIdeals m hm,
    ker_artinMap_inf_eq_normGroup_of_rayIdeals_le m hm hram ((rayIdeals_anti _ _ hd).trans hk)⟩
  rw [artinMap_ofPrime]
  exact (isFrobeniusAbove_iff_frobeniusElement_eq v (hram v hv) σ).trans eq_comm

theorem artin_reciprocity (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m₀ ∣ m →
        (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ σ : Gal(L/K), IsFrobeniusAbove v σ ↔ σ = artinMap L (ofPrime v)) ∧
        (coprimeIdeals m).map (artinMap L) = ⊤ ∧ (artinMap L).ker ⊓ coprimeIdeals m = normGroup L m := by
  obtain ⟨m₀, hm₀, hr, hk⟩ := exists_rayIdeals_le_ker_artinMap (K := K) (L := L)
  exact ⟨m₀, hm₀, hr, artin_reciprocity_of_rayIdeals_le_ker m₀ hr hk⟩

example : ArtinReciprocityStatement := artin_reciprocity

end ClassFieldTheory
