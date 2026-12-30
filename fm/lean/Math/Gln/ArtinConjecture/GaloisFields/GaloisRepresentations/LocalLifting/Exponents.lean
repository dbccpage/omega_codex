import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.AdicLimits
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open ArtinGalois.Lift

variable {n : ℕ} {A : Type} [CommRing A] (I : Ideal A)

abbrev ReductionModIdealPow (j : ℕ) : GeneralLinearSemidirectSign n A →* GeneralLinearSemidirectSign n (A ⧸ I ^ j) := semidirectGLMap (Ideal.Quotient.mk (I ^ j))

variable {I}

theorem reductionModIdealPow_eq_iff (j : ℕ) (a b : GeneralLinearSemidirectSign n A) :
    ReductionModIdealPow I j a = ReductionModIdealPow I j b ↔ CongrModIdealPow I j a.left.val b.left.val ∧ a.right = b.right := by
  rw [cg_iff_map]
  constructor
  · intro h
    have h1 := congrArg SemidirectProduct.left h
    have h2 := congrArg SemidirectProduct.right h
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact SemidirectProduct.ext h1 h2

theorem eq_of_forall_reductionModIdealPow_eq [IsHausdorff I A] {a b : GeneralLinearSemidirectSign n A} (h : ∀ j, ReductionModIdealPow I j a = ReductionModIdealPow I j b) : a = b := by
  have h1 : a.left.val = b.left.val := mat_sep (I := I) fun j => ((reductionModIdealPow_eq_iff j a b).1 (h j)).1
  exact SemidirectProduct.ext (Units.ext h1) ((reductionModIdealPow_eq_iff 0 a b).1 (h 0)).2

theorem exists_limit_reductionModIdealPow [IsAdicComplete I A] (X : ℕ → GeneralLinearSemidirectSign n A) (h : ∀ j, ReductionModIdealPow I j (X j) = ReductionModIdealPow I j (X (j + 1))) :
    ∃ L : GeneralLinearSemidirectSign n A, ∀ j, ReductionModIdealPow I j L = ReductionModIdealPow I j (X j) := by
  have hr : ∀ j, (X j).right = (X 0).right := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih]; exact (((reductionModIdealPow_eq_iff j _ _).1 (h j)).2).symm
  obtain ⟨L, hL⟩ := gl_lim (I := I) (fun j => (X j).left) fun j => ((reductionModIdealPow_eq_iff j _ _).1 (h j)).1
  exact ⟨⟨L, (X 0).right⟩, fun j => (reductionModIdealPow_eq_iff j _ _).2 ⟨hL j, (hr j).symm⟩⟩

theorem lev_hom [IsAdicComplete I A] (H : Subgroup CharactersWithLocalConditions.G) (X : ℕ → CharactersWithLocalConditions.G → GeneralLinearSemidirectSign n A)
    (hc : ∀ j, ∀ g ∈ H, ReductionModIdealPow I j (X j g) = ReductionModIdealPow I j (X (j + 1) g))
    (hh : ∀ j, ∀ a ∈ H, ∀ b ∈ H, ReductionModIdealPow I j (X j (a * b)) = ReductionModIdealPow I j (X j a * X j b)) :
    ∃ σ : CharactersWithLocalConditions.G → GeneralLinearSemidirectSign n A, (∀ g ∈ H, ∀ j, ReductionModIdealPow I j (σ g) = ReductionModIdealPow I j (X j g)) ∧
      ∀ a ∈ H, ∀ b ∈ H, σ (a * b) = σ a * σ b := by
  have key : ∀ g, ∃ L : GeneralLinearSemidirectSign n A, g ∈ H → ∀ j, ReductionModIdealPow I j L = ReductionModIdealPow I j (X j g) := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨L, hL⟩ := exists_limit_reductionModIdealPow (I := I) (fun j => X j g) fun j => hc j g hg
      exact ⟨L, fun _ => hL⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose σ hσ using key
  refine ⟨σ, fun g hg => hσ g hg, fun a ha b hb => eq_of_forall_reductionModIdealPow_eq (I := I) fun j => ?_⟩
  rw [map_mul, hσ _ (H.mul_mem ha hb), hσ a ha, hσ b hb, hh j a ha b hb, map_mul]

section fin
variable (n A)

theorem fin_q [IsNoetherianRing A] (I : Ideal A) [Finite (A ⧸ I)] (j : ℕ) : Finite (A ⧸ I ^ j) :=
  Ideal.finite_quotient_pow (IsNoetherian.noetherian I) j

theorem finite_semidirectGL (B : Type) [CommRing B] [Finite B] : Finite (GeneralLinearSemidirectSign n B) :=
  Finite.of_injective (fun x : GeneralLinearSemidirectSign n B => (x.left, x.right)) fun x y h => by
    simp only [Prod.mk.injEq] at h; exact SemidirectProduct.ext h.1 h.2

variable (I)
def oo (j : ℕ) : ℕ := 2 * ∏ i ∈ Finset.range (j + 1), Nat.card (GeneralLinearSemidirectSign n (A ⧸ I ^ i))

theorem card_pos [IsNoetherianRing A] [Finite (A ⧸ I)] (i : ℕ) : 0 < Nat.card (GeneralLinearSemidirectSign n (A ⧸ I ^ i)) := by
  have := fin_q A I i
  have := finite_semidirectGL n (A ⧸ I ^ i)
  exact Nat.card_pos

theorem zero_lt_oo [IsNoetherianRing A] [Finite (A ⧸ I)] (j : ℕ) : 0 < oo n A I j :=
  Nat.mul_pos two_pos (Finset.prod_pos fun i _ => card_pos n A I i)

theorem levelExponent_dvd_of_le {i j : ℕ} (h : i ≤ j) : oo n A I i ∣ oo n A I j :=
  Nat.mul_dvd_mul_left 2 (Finset.prod_dvd_prod_of_subset _ _ _ fun x hx => Finset.mem_range.2 (by
    have := Finset.mem_range.1 hx; omega))

theorem two_dvd_levelExponent (j : ℕ) : 2 ∣ oo n A I j := dvd_mul_right 2 _

theorem card_dvd_levelExponent {i j : ℕ} (h : i ≤ j) : Nat.card (GeneralLinearSemidirectSign n (A ⧸ I ^ i)) ∣ oo n A I j :=
  (Finset.dvd_prod_of_mem (fun i => Nat.card (GeneralLinearSemidirectSign n (A ⧸ I ^ i))) (Finset.mem_range.2 (by omega))).trans
    (dvd_mul_left _ _)

theorem Md_pow_oo_eq_one {i j : ℕ} (h : i ≤ j) (x : GeneralLinearSemidirectSign n A) : ReductionModIdealPow I i (x ^ oo n A I j) = 1 := by
  obtain ⟨c, hc⟩ := card_dvd_levelExponent n A I h
  rw [map_pow, hc, pow_mul, pow_card_eq_one', one_pow]

end fin
end ArtinGaloisProofs.LocalAuxiliaryPrimes
