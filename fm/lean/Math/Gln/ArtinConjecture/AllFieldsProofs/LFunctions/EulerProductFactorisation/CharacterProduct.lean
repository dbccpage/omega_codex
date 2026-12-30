import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.CharacterProductStatement
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
open scoped Classical
open Polynomial

namespace ArtinAllFieldsLemmas.CharacterProductPolynomial

lemma prod_one_sub_root_mul_X {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (h : IsPrimitiveRoot ζ n) :
    ∏ z ∈ nthRootsFinset n (1 : K), (1 - C z * X) = 1 - X ^ n := by
  have hC : IsPrimitiveRoot (C ζ) n := h.map_of_injective C_injective
  have hset : nthRootsFinset n (1 : K[X]) =
      (nthRootsFinset n (1 : K)).image C := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_nthRootsFinset hn] at hw ⊢
      rw [← C_pow, hw, C_1]
    · rw [Finset.card_image_of_injective _ C_injective, h.card_nthRootsFinset,
        hC.card_nthRootsFinset]
  have key := hC.pow_sub_pow_eq_prod_sub_mul (1 : K[X]) X hn
  rw [one_pow, hset, Finset.prod_image C_injective.injOn] at key
  exact key.symm

variable {A K : Type*} [CommGroup A] [Finite A] [Field K]
  [HasEnoughRootsOfUnity K (Monoid.exponent A)]

lemma finite_char : Finite (A →* Kˣ) :=
  Nat.finite_of_card_ne_zero
    (by rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne')

lemma image_eval [Fintype (A →* Kˣ)] (t : A) :
    Finset.univ.image (fun α : A →* Kˣ => (α t : K)) = nthRootsFinset (orderOf t) (1 : K) := by
  have hf : 0 < orderOf t := orderOf_pos t
  haveI : NeZero (orderOf t) := ⟨hf.ne'⟩
  haveI := HasEnoughRootsOfUnity.of_dvd K (Monoid.order_dvd_exponent t)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (orderOf t)
  let φ : (A →* Kˣ) →* Kˣ := MonoidHom.eval t
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hz
    rw [mem_nthRootsFinset hf, ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one,
      map_one, Units.val_one]
  · rw [hζ.card_nthRootsFinset]
    have hcard : Nat.card φ.range
        = (Finset.univ.image (fun α : A →* Kˣ => (α t : K))).card := by
      rw [show (fun α : A →* Kˣ => (α t : K)) = Units.val ∘ φ from rfl, ← Finset.image_image,
        Finset.card_image_of_injective _ Units.val_injective]
      exact Nat.subtype_card _ (fun x => by simp)
    rw [← hcard]
    refine Nat.le_of_dvd Nat.card_pos (orderOf_dvd_of_pow_eq_one ?_)
    apply (CommGroup.forall_apply_eq_apply_iff A (M := K)).1
    intro α
    rw [map_pow, map_one]
    have h := pow_card_eq_one' (x := (⟨φ α, ⟨α, rfl⟩⟩ : φ.range))
    exact congrArg Subtype.val h

lemma charPoly_prod (t : A) :
    ∏ᶠ α : A →* Kˣ, (1 - C ((α t : K)) * X) =
      (1 - X ^ orderOf t) ^ (Nat.card A / orderOf t) := by
  haveI := finite_char (A := A) (K := K)
  haveI := Fintype.ofFinite (A →* Kˣ)
  have hf : 0 < orderOf t := orderOf_pos t
  haveI : NeZero (orderOf t) := ⟨hf.ne'⟩
  haveI := HasEnoughRootsOfUnity.of_dvd K (Monoid.order_dvd_exponent t)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (orderOf t)
  let g : (A →* Kˣ) →* K := (Units.coeHom K).comp (MonoidHom.eval t)
  have exists_place_above₆ : ∀ z ∈ nthRootsFinset (orderOf t) (1 : K),
      (Finset.univ.filter (fun α : A →* Kˣ => (α t : K) = z)).card
        = Nat.card A / orderOf t := by
    intro z hz
    have hsum := Finset.card_eq_sum_card_image (fun α : A →* Kˣ => (α t : K)) Finset.univ
    have hmem : ∀ w ∈ nthRootsFinset (orderOf t) (1 : K), w ∈ Set.range g := by
      intro w hw
      rw [← image_eval t] at hw
      obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨α, rfl⟩
    have hconst : ∀ w ∈ nthRootsFinset (orderOf t) (1 : K),
        (Finset.univ.filter (fun α : A →* Kˣ => (α t : K) = w)).card
          = (Finset.univ.filter (fun α : A →* Kˣ => (α t : K) = z)).card :=
      fun w hw => MonoidHom.card_fiber_eq_of_mem_range g (hmem w hw) (hmem z hz)
    rw [image_eval t, Finset.sum_const_nat hconst,
      hζ.card_nthRootsFinset, Finset.card_univ, ← Nat.card_eq_fintype_card,
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hsum
    rw [hsum, Nat.mul_div_cancel_left _ hf]
  rw [finprod_eq_prod_of_fintype,
    Finset.prod_comp (fun z : K => (1 - C z * X)) (fun α : A →* Kˣ => (α t : K)),
    image_eval t, Finset.prod_congr rfl (fun z hz => by rw [exists_place_above₆ z hz]),
    Finset.prod_pow, prod_one_sub_root_mul_X hf hζ]

end ArtinAllFieldsLemmas.CharacterProductPolynomial

theorem ArtinAllFieldsProofs.Z.B.headCharPoly_holds : ArtinAllFieldsProofs.Z.B.HeadCharPoly := by
  unfold ArtinAllFieldsProofs.Z.B.HeadCharPoly
  intro p _ A _ _ t
  haveI : NeZero (Monoid.exponent A : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  exact ⟨CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p],
    ArtinAllFieldsLemmas.CharacterProductPolynomial.charPoly_prod t⟩
