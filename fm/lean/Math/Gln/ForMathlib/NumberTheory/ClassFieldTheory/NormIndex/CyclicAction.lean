import Gln.ForMathlib.GroupTheory.HerbrandQuotient.Basic
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealNorm
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.SUnits
import Gln.ForMathlib.NumberTheory.NumberField.ResidueField

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory HerbrandQuotient
open scoped Classical IsMulCommutative

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
theorem apply_iterate_eq_pow_apply {M : Type} (e : M → M) (j : M → L) (σ : Gal(L/K)) (h : ∀ x, j (e x) = σ (j x))
    (i : ℕ) (x : M) : j (e^[i] x) = (σ ^ i) (j x) :=
  (Function.Semiconj.iterate_right h i x).trans (by rw [AlgEquiv.coe_pow])

theorem hasPeriod_finrank_of_injective [IsGalois K L] {M : Type} [CommGroup M] (e : M →* M) (j : M → L)
    (hj : Function.Injective j) (σ : Gal(L/K)) (h : ∀ x, j (e x) = σ (j x)) :
    HasPeriod e (Module.finrank K L) := by
  refine ⟨Module.finrank_pos, fun x => hj ?_⟩
  rw [apply_iterate_eq_pow_apply e j σ h, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  rfl

theorem prod_pow_apply_eq_norm [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (x : L) : ∏ i ∈ Finset.range (Module.finrank K L), (σ ^ i) x
      = algebraMap K L (Algebra.norm K x) := by
  rw [Algebra.norm_eq_prod_automorphisms, ← IsGalois.card_aut_eq_finrank,
    ← IsCyclic.image_range_card hσ, Finset.prod_image]
  rw [← orderOf_eq_card_of_forall_mem_zpowers hσ, Finset.coe_range]
  exact pow_injOn_Iio_orderOf

theorem unitsAlgebraMap_normUnits [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ) (x : Lˣ) :
    unitsAlgebraMap K L (normUnits K L x) = normMap (galUnits σ) (Module.finrank K L) x := by
  apply Units.ext
  rw [normMap_apply, Units.coe_prod]
  simp only [apply_iterate_eq_pow_apply (galUnits σ) Units.val σ fun _ => rfl]
  exact (prod_pow_apply_eq_norm σ hσ x).symm

theorem coe_normMap_eq_norm [IsGalois K L] (σ : Gal(L/K)) (hσ : ∀ τ : Gal(L/K), τ ∈ Subgroup.zpowers σ)
    (E : Subgroup Lˣ) (e : E →* E) (he : ∀ x, (e x : Lˣ) = galUnits σ x) (x : E) :
    ((normMap e (Module.finrank K L) x : Lˣ) : L) = algebraMap K L (Algebra.norm K ((x : Lˣ) : L)) := by
  rw [normMap_apply, ← prod_pow_apply_eq_norm σ hσ, Subgroup.val_finsetProd, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact apply_iterate_eq_pow_apply e (fun y : E => ((y : Lˣ) : L)) σ (fun y => by rw [he]; rfl) i x

theorem galUnits_mem_sUnits (σ : Gal(L/K)) (m : Ideal (𝓞 K)) (x : Lˣ) (hx : x ∈ sUnits (extendIdeal L m)) :
    galUnits σ x ∈ sUnits (extendIdeal L m) := by
  rw [mem_sUnits] at hx ⊢
  intro w hw
  obtain ⟨w', hb, hv⟩ := exists_valuation_gal_apply_eq w σ
  exact (hv _).trans (hx w' (by rwa [dvd_extendIdeal_iff, hb, ← dvd_extendIdeal_iff]))

theorem exists_units_action_and_sUnits_action (σ : Gal(L/K)) (m : Ideal (𝓞 K)) :
    (∃ a : (𝓞 L)ˣ →* (𝓞 L)ˣ, ∀ u, (((a u : (𝓞 L)ˣ) : 𝓞 L) : L) = σ ((u : 𝓞 L) : L)) ∧
    (∃ e : sUnits (extendIdeal L m) →* sUnits (extendIdeal L m), ∀ x, (e x : Lˣ) = galUnits σ x) := by
  refine ⟨⟨Units.map (RingOfIntegers.mapRingHom (σ : L →+* L) : 𝓞 L →* 𝓞 L), fun u => rfl⟩, ?_⟩
  exact ⟨restrictStable _ _ (galUnits_mem_sUnits σ m), fun x => rfl⟩

end ClassFieldTheory
