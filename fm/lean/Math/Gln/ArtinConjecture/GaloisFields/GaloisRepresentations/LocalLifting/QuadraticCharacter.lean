import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.FrobeniusDegree
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Lift IsLocalRing

section ring
variable {A : Type} [CommRing A] [IsLocalRing A] {J : Ideal A}

theorem unit_of_mk (hJ : J ≠ ⊤) {y : A} (h : IsUnit (Ideal.Quotient.mk J y)) : IsUnit y := by
  by_contra hy
  obtain ⟨z, hz⟩ := h.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq] at hz
  have h1 : y * z - 1 ∈ maximalIdeal A := IsLocalRing.le_maximalIdeal hJ hz
  have h2 : y * z ∈ maximalIdeal A := Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hy)
  have h3 := sub_mem h2 h1
  rw [sub_sub_cancel] at h3
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem lift_gl (hJ : J ≠ ⊤) {n : ℕ} (X : GL (Fin n) (A ⧸ J)) :
    ∃ Y : GL (Fin n) A, Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Y = X := by
  choose s hs using Ideal.Quotient.mk_surjective (I := J)
  have e : (Ideal.Quotient.mk J).mapMatrix (X.val.map s) = X.val := by ext i j; simp [hs]
  obtain ⟨Y, hY⟩ : IsUnit (X.val.map s) := (Matrix.isUnit_iff_isUnit_det _).2 (unit_of_mk hJ (by
    rw [RingHom.map_det, e]; exact (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit))
  exact ⟨Y, Units.ext (by rw [← e, ← hY]; rfl)⟩

theorem quot_local (hJ : J ≠ ⊤) : IsLocalRing (A ⧸ J) :=
  haveI := Ideal.Quotient.nontrivial_iff.2 hJ
  IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

theorem mk_max (hJ : J ≠ ⊤) [IsLocalRing (A ⧸ J)] {a : A} (ha : a ∈ maximalIdeal A) :
    Ideal.Quotient.mk J a ∈ maximalIdeal (A ⧸ J) :=
  (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 ha (unit_of_mk hJ hu)

theorem map_max_pow (hJ : J ≠ ⊤) [IsLocalRing (A ⧸ J)] (j : ℕ) {a : A} (ha : a ∈ maximalIdeal A ^ j) :
    Ideal.Quotient.mk J a ∈ maximalIdeal (A ⧸ J) ^ j := by
  have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk J) ha
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (mk_max hJ hx)) j h1

def piJ (hJ : J ≠ ⊤) [IsLocalRing (A ⧸ J)] (j : ℕ) :
    A ⧸ maximalIdeal A ^ j →+* (A ⧸ J) ⧸ maximalIdeal (A ⧸ J) ^ j :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)) fun a ha => by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using map_max_pow hJ j ha

theorem quotientPowMap_comp_mk (hJ : J ≠ ⊤) [IsLocalRing (A ⧸ J)] (j : ℕ) :
    (piJ hJ j).comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J) := by
  ext a; rfl

omit [IsLocalRing A] in
theorem sep_quot [IsNoetherianRing A] [IsLocalRing (A ⧸ J)] {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) (A ⧸ J)} (h : ∀ j, CongrModIdealPow (maximalIdeal (A ⧸ J)) j X Y) : X = Y := by
  ext a b
  have : X a b - Y a b ∈ ⨅ j : ℕ, maximalIdeal (A ⧸ J) ^ j := Ideal.mem_iInf.2 fun j => h j a b
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top, Ideal.mem_bot] at this
  exact sub_eq_zero.1 this
end ring

theorem semidirectGLMap_comp {n : ℕ} {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : GeneralLinearSemidirectSign n A) : semidirectGLMap f (semidirectGLMap g x) = semidirectGLMap (f.comp g) x := by
  ext i j <;> rfl

section chi
variable {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) (hd0 : 0 < d)
include hd

theorem apply_sq (g : G) : (g δ) ^ 2 = δ ^ 2 := by
  rw [← map_pow, hd, map_neg, map_ratCast]

include hd0 in
theorem ne0 : δ ≠ 0 := by
  rintro rfl
  have : ((d : ℚ) : Qb) = 0 := by
    have := hd; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_eq_neg] at this
    exact this
  exact hd0.ne' (by exact_mod_cast this)

theorem apply_eq_or_eq_neg₂ (g : G) : g δ = δ ∨ g δ = -δ := sq_eq_sq_iff_eq_or_eq_neg.1 (apply_sq hd g)

include hd0 in
theorem chi_mul (a b : G) : chi δ (a * b) = chi δ a * chi δ b := by
  have h0 := ne0 hd hd0
  have hne : -δ ≠ δ := fun h => h0 (by linear_combination (-1 / 2 : Qb) * h)
  unfold chi
  rw [AlgEquiv.mul_apply]
  rcases apply_eq_or_eq_neg₂ hd b with hb | hb <;> rcases apply_eq_or_eq_neg₂ hd a with ha | ha
  · simp [hb, ha]
  · simp [hb, ha, hne]
  · rw [hb, map_neg, ha]; simp [hne]
  · rw [hb, map_neg, ha, neg_neg]; simp [hne]
end chi

theorem chi_one_of {δ : Qb} {g : G} (h : g δ = δ) : chi δ g = 1 := by simp [chi, h]

section pw
variable {n : ℕ} {A : Type} [CommRing A] {I : Ideal A}

theorem reductionModIdealPow_pow_mod {j o : ℕ} {x : GeneralLinearSemidirectSign n A} (h : ReductionModIdealPow I j (x ^ o) = 1) (m : ℕ) :
    ReductionModIdealPow I j (x ^ (m % o)) = ReductionModIdealPow I j (x ^ m) := by
  conv_rhs => rw [← Nat.div_add_mod m o, pow_add, pow_mul, map_mul, map_pow, h, one_pow, one_mul]

end pw
end ArtinGaloisProofs.LocalAuxiliaryPrimes
